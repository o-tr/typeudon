# Local patches to tsrs

The compiler pins tsrs at one upstream revision (`rust/Cargo.toml`). The pinned revision keeps the
checker's type builders `pub(crate)`, and the compiler needs them to build the array type of a rest
tuple's trailing elements, which no exported entry point can produce for an inferred tuple.
Forking tsrs would add a repository to maintain, so the change is kept here as a patch, the way
`patch-package` keeps one for an npm dependency.

## Patches

- `0001-expose-type-builders.patch`: visibility only, see below.
- `0002-cache-left-operand-of-arithmetic.patch`: the checker keeps the type of a left operand that is
  itself an arithmetic operation, so a left-deep chain (`a + a + ... + a`) is checked once. Without it
  every question about the type of a link re-checked all links beneath it, and each identifier check
  walks its ancestors, which made 3,500 terms take 100 s (cubic). The type of such an operation depends
  on the node alone (arithmetic operands have no contextual type); nothing is kept while a flow loop is
  being analysed. A type found by a type-only check serves only type-only questions, because that check
  may skip diagnostics that a full check reports.
- `0003-cache-flow-container-walks.patch`: the checker keeps, per node, the control flow container and
  whether a node is in an ambient or type node, so `checkIdentifier` walks the ancestors of a node once.
  Without it every identifier of an expression of depth d walked d ancestors, which made a sum of 3,200
  locals (a left-deep chain) take 158 s in the frontend and now 4 s. The walks depend on the tree alone,
  which is not changed after it is parsed. It matters where `0002` does not apply: a chain of 1,900
  locals joined by `||` compiles in 7 s with it and 24 s without. On a `+` chain alone the two
  patches hide each other.
- `0004-type-parameter-instance.patch`: a checker carries `type_parameter_instance`, a list of
  (type parameter symbol, concrete type). A written reference to such a parameter resolves to the concrete
  type, so a generic body checked by that checker sees the types, and the control-flow narrowing, of one
  instantiation. Why a checker of its own: node and symbol links keep the first answer, so a second
  environment on the pooled checker would read the first one. The list is empty for every other checker,
  so nothing else changes. Used by `OwnedProgram::instance_checker`.
- `0006-expose-type-of-expression-without-context.patch`: `Checker::get_type_of_expression_without_context`
  checks an expression with no contextual type. Why: an object literal that is an argument asks its call
  for the contextual type, which resolves the signature of the call with the type parameter unbound,
  and the checker of an instance keeps that first answer.
- `0008-forget-binding-caches.patch`: adds `Checker::forget_binding_caches`, which drops node and
  signature links and clears the cached value symbol types of the project file. Resolving the aliases of the
  type arguments types nodes before `type_parameter_instance` is installed, caching the generic
  declaration's parameter types unbound; the fresh instance checker has registered nothing yet, so
  forgetting those links makes it resolve the body under the bound parameters. Default-library
  initialization links stay. Used by `OwnedProgram::instance_checker`.
- `0009-declared-type-override.patch`: `get_type_of_symbol` consults `type_parameter_instance` for
  any symbol, so a checker can also give a local declaration a narrower type than its written one.
  Used by a generator loop copy whose loop variable takes the yielded value's type when the declared
  element type has no representation (`check_scope_instances`).
- `0010-type-node-instance.patch`: a checker carries `type_node_instance`, a list of (type node,
  type); that written type node resolves to the given type, so the declaration and everything that
  reads it (contextual types, inference, narrowing) see it. Used for a `@UdonSynced` `string[]`
  field, whose elements can be `null` on arrival (`check::synced_strings`).
- `0011-absent-number-index.patch`: `Checker::absent_number_index` makes a read through the sole number
  index signature of an object with no other members (`Record<number, V>`) answer `V | undefined`, as
  `noUncheckedIndexedAccess` does for every index signature, and `is_number_index_signature_only_type`
  names those objects. Why: the compiler stores such an object as a map, where a missing key reads
  `undefined`, and the checker is what gives every use of the read its type.
- `0012-keep-reference-flow-types.patch`: the checker keeps the flow type of a reference per
  (reference, declared type, initial type, flow container) when nothing provisional was in progress,
  and `Checker::flow_frames` counts the flow walk work. Why: the upstream flow memo stores nothing
  under the reduce label of a try/finally statement, so the compiler's post-check questions walked
  all earlier try/finally statements again for each reference. The check itself is `0013`'s
  part.
- `0013-flow-memo-across-reduce-labels.patch`: the flow memo and the reachability cache keep answers
  past a try/finally statement. A `ReduceLabel` replaces the antecedents of a finally label, which
  no key has, so both used to keep nothing under one, and every later reference walked all earlier
  statements again (quadratic in their number). The binder marks finally labels
  (`FlowFlags::FinallyLabel`), and only a frame that read such a label without having passed the
  `ReduceLabel` itself is kept out. A frame that left a value found under a reduce label in
  `sharedFlows` or the loop cache is kept out too, and after consuming such a value a frame asks the
  memo only where its iteration ends: later walks reuse the recorded values, so a memo answer that
  skipped recording one would change their types. Upstream guards the same reuse more coarsely, for
  every shared node under a reduce label (`4881c66c`): it walks again without the memo, and keeps
  nothing of the frame. The patch removes both, since with either one kept the walks past earlier
  try/finally statements are quadratic again; the tests of the compiler cover
  upstream's two cases for them. `TSRS_FLOW_MEMO=0` turns off the memo but not the reachability cache, so
  the full baseline is a build without this patch.
- `0014-literal-text-only-for-large-literals.patch`: `check_grammar_numeric_literal` copies the
  source text of a literal only when its value is above 2^53 - 1. Why: an expression is checked again
  with each expression around it, so a chain of n conditionals copied about n^2 literal texts.
- `0015-expose-checker-state.patch`: visibility only. The type of a binding pattern, the unfreshened
  `true` and `false` types, the global `Object`, `Array`, `ReadonlyArray` and `String` types, and the
  mapper of a signature become `pub`.
- `0016-type-name-has-no-location-type.patch`: `get_type_at_location` answers the error type for the
  name inside a type node (the `F` of `F<number>`). Upstream now answers the declared type, as
  TypeScript does, and the compiler asks every node of a subtree for its value type: the declared
  `F<T>` was registered as a function value type and the compilation failed. It can be dropped once
  those sweeps skip type nodes.
- `0017-absent-sent-value.patch`: a checker with `absent_sent_value` types the value of a `yield` with
  `undefined` beside what the generator declares to be sent. Why: `next()` sends nothing, which the
  library's types allow for any generator, and the declared type of a variable alone does not say it,
  because the assigned type narrows it.

## How it works

- `0001-expose-type-builders.patch` widens `create_array_type`, `create_type_reference` and
  `instantiate_type` of `tsrs_checker` from `pub(crate)` to `pub`. It changes no behaviour.
- `rust/scripts/apply-tsrs-patches.sh` fetches the pinned revision into `.vendor/tsrs` (untracked)
  and applies every `*.patch` here in name order. It is idempotent: a stamp of the revision and the
  patch contents makes a repeat run a no-op, and a changed pin or patch rebuilds the checkout.
  The package build (`scripts/build-rust-tools.mjs`) and the CI setup run it; run it by hand once
  after a fresh clone, before the first `cargo` command in `rust/`.
- The `[patch."https://github.com/oxc-project/tsrs"]` table in `rust/Cargo.toml` points every tsrs
  crate at that checkout. All of them have to come from it: the checker would otherwise see two copies
  of the core types. Cargo.lock therefore records them as path crates; the licence list
  (`scripts/rust-dependency-licenses.mjs`) still lists them under the upstream git source.
- The checkout lives outside `rust/` because Cargo reads a path dependency's workspace root by
  walking up from it, and inside `rust/` it would find this workspace and reject the crates.
- `0018-expose-inferred-type-predicate.patch`: visibility only. A written `x is T` is accepted only
  where TypeScript infers the same predicate from the function's body, so the compiler asks for that
  inference.
- `0019-predicates-keep-their-type.patch`: stricter than TypeScript. One predicate is assignable to
  another only when their types are assignable both ways, and a union of predicates over different
  types, or with a member that has none, is no predicate. Either widening makes the false branch exclude values it was never tested for.
- `0020-class-predicates-exclude-by-identity.patch`: stricter than TypeScript. A false answer from a
  predicate for a class excludes only that class and its subclasses, as a false `instanceof` does, not
  every type of the same shape.
- `0021-number-is-not-assignable-to-enum.patch`: stricter than TypeScript. A `number` is assignable to
  no numeric enum, so no spelling puts a value that is no member into one; comparing the two still checks.
- `0022-overload-implementation-answers-the-overload.patch`: stricter than TypeScript. An overload is
  compatible only when what the implementation returns is assignable to what the overload returns, so a
  caller never gets a value its overload excludes. An overload returning `void` still ignores it.
- `0023-absent-captures.patch`: types a capturing group that takes no part in a match as
  `undefined`. In the bundled libraries the match arrays take a type parameter for their entries,
  `string` by default, which the signatures that return them give as `string | undefined`; `split` by
  a regular expression and `groups` answer the same. The default type argument keeps the standard
  authored non-generic `RegExpExecArray` name; patch 0034 makes a declaration with that annotation
  take the actual result's element carrier.
  The checker gives `string` entries to `exec`, `match`, `matchAll` and `split` where the pattern is
  known (a literal, an unannotated `const`, or a field whose shared stability proof in patch 0033
  holds) and no group of it can be left out. Why: the library's `string`
  let a callback typed `string` be run with the rules for holes, which skips or misreads the entry.

- `0026-keep-nested-value-types.patch`: a checker whose `keep_value_types` is set keeps the type of an
  object literal or a conditional, and the contextual type of an object literal, once found. Why: a
  question about one node of a nested value checks the whole value beneath it and climbs through the
  literals around it, so n nested literals took n^4 work. The compiler sets the flag after the
  program's diagnostics are in, so the type check itself is unchanged; nothing is kept or read under a
  forced contextual type, an inference or a flow loop. A kept literal is given out as a new type, and so
  are the literals nested in it, as a check would: the compiler tells by a type's identity which
  question it has answered.

## Changing or dropping a patch

- To add one, edit a checkout of the pinned revision, write the diff against it into a new
  `NNNN-name.patch` (paths relative to the tsrs root, `a/` and `b/` prefixes), and rerun the script.
- To bump the pin, change the `rev` of every tsrs entry in `rust/Cargo.toml`, rerun the script and
  fix any patch that no longer applies. Then run `python3 scripts/mdn-attribution.py --check` from the
  repository root in the same change: the bundled libraries come from tsrs, so the MDN notice has to be
  regenerated with them (`rust/README.md`).
- To drop a patch once upstream exposes the API: delete the file. With no patch left, delete the
  script, the `[patch]` table, the two script call sites, the `.vendor` entry of `.gitignore` and the
  patched-source handling in `scripts/rust-dependency-licenses.mjs`, then run `cargo update -p tsrs_core`
  to restore the git source in Cargo.lock.

## Licence

tsrs is Apache-2.0 (`rust/third_party/licenses/tsrs-LICENSE.txt`). The patch file is the notice of
modification the licence asks for; `NOTICE` states that the revision is used with it. No
text of tsrs is copied into the compiler's own sources; only its tests hold two test programs of tsrs,
`testdata/flow-memo/try-finally-reused-node` and `testdata/regressions/flow-memo-finally`, and
name them.
- `0024-strict-method-parameters.patch`: a method signature of the program (a source or target that no
  declaration file declares) compares its parameters one way, as `strictFunctionTypes` does for function
  types. Why: TypeScript compares methods both ways, so an implementation, an override or a literal could
  take less than a call through the wider type passes (`take(a: string[])` as
  `take(a: (string | undefined)[])`), and the compiler trusts the narrower type. The methods of
  declaration files stay as TypeScript has them: strict, no array of a narrower type would be an array of
  the wider one. What the library's own methods let through stays with `check::shared_writes`.
- `0025-absent-contextual-sent-value.patch`: `0017` for the rest of the cases. A checker of a program with
  `noUncheckedIndexedAccess` sets `absent_sent_value` itself, so every check of the authored text has it (a
  linked graph included). Where the type to send is `any`, or there is none, the value of a `yield` is
  `undefined` in that check. Why: `any | undefined` is `any`, which `const got: number = yield 1` takes without
  an error, and `next(value)` of such a generator that reads the value is refused, so it is `undefined`.
- `0027-expose-canonical-signature.patch`: visibility only, `get_canonical_signature`. Why:
  `check::shared_writes` compares the methods of two types, and a method of an instantiated generic has
  type parameters of its own, so without the canonical form `then<R>` never stops answering new types.
- `0028-keep-readonly-arrays-when-narrowed.patch`: stricter than TypeScript. A test that names a
  mutable array type (`Array.isArray`, `instanceof Array`, a predicate) leaves a readonly array or
  tuple readonly. Why: TypeScript narrows it to a type that can be written, and the value can be an
  array of narrower elements (`"a"[]` held as `readonly string[]`), which the compiler relies on and
  `check::shared_writes` does not follow into readonly holders.
- `0029-pattern-replacer-parameters.patch`: `get_contextual_signature` of a function written as the
  replacement of the library `String.replace` / `replaceAll` answers the parameters the pattern gives
  (the match, one per capturing group, the offset, the text) where the pattern is one patch 0023 reads:
  written at the call or held by an unannotated `const` or a field whose shared stability proof
  holds. Why: the library
  types everything after the match `any`. A group is `string | undefined` where a match can leave it
  out, which one parser now answers for this and for match arrays.
- `0030-expose-return-flow.patch` makes the checker's implicit-return and explicit
  flow-node reference queries public. The frontend uses the same flow engine as
  predicate inference at each return, with the full input or claimed subset as
  the initial type. No changes to narrowing or inference.
- `0031-expose-write-type.patch` makes `get_write_type_of_symbol` public so
  view writes use the setter parameter instantiated by the checker for the
  concrete property, including setters whose read and write types differ.
- `0032-constructed-pattern-flags.patch`: the existing checked constructor origin carries the
  actual constant flags along with its cooked body. The scanner authenticates the flags using its
  existing flag identities. A global `String.match` returns the matched texts, not the optional
  capture entries; the checker can use the total-string result in that case. The exported
  constructor origin is consumed by the same matcher pipeline as literals, without constructing
  or re-parsing a fake regular-expression literal.
- `0033-shared-field-stability-proof.patch`: `ProgramOptions` and `Program` carry a compiler
  callback, copied to every fresh or forked checker; `written_pattern` delegates a property
  declaration to it instead of a syntactic modifier/constructor scan. The one proof is owned by
  `frontend-check/src/check/field_stability.rs` and consumed by both the checker and the compiler's
  pattern consumer, covering actual declaration identity, writes, initialization order and
  receiver/key exposure. The checker also exposes whether a value symbol's type result is already
  cached and the declaration-derived type for a proof query made while another declaration is
  still being typed; the proof uses those answers transiently so a later use of that declaration
  does not enter a false resolution cycle or cache a provisional type.

- `0034-match-result-declaration-carrier.patch`: `ProgramOptions`, `Program` and every checker carry
  the compiler's effective result/declaration carrier callback for an annotated match array
  variable. The checker asks it for the declared type of a variable with an initializer; the proof
  in `frontend-check/src/check/regexp_carrier.rs` reads the initializer's checked actual result
  carrier and gives the declared library interface that same optional element carrier while keeping
  its nullability and declaration identity. The checker's symbol type and the compiler's
  registration therefore consume one proof, without a written generic argument or blanket cast.

- `0035-shared-written-pattern-alias-origin.patch`: a checked copied pattern
  consumes the compiler's complete stable alias origin (declaration identity,
  initialization, field stability, and cycle protection), shared with the
  lowering pattern consumer. Direct pattern and one-declaration behavior stays
  unchanged; newly recovered aliases must be inferred stable local declarations
  with an actual literal or checked constant library constructor terminal.
  Result and replacement-signature checks both use the existing pattern
  semantics, without substituting the held receiver or duplicating match loops.

- `0036-evaluation-flow.patch` records the binder's evaluation order for
  function blocks alongside the ordinary narrowing graph. It retains both
  outcomes of relational tests, the actual identifier occurrences, completed
  initializers and writes, calls, and completion targets. A labelled continue
  of a for statement reaches its incrementor. The checker still uses its own
  labels and conditions. Unsupported forms mark the block opaque and an
  oversized block has no receipt.

- `0037-iterable-evaluation.patch` separates synchronous iterable evaluation
  from the repeated iterator step. Both step outcomes include user effects.
  Jumps across a loop include iterator close. Asynchronous iteration remains
  opaque. Union annotations carry no execution edges.

- `0038-settled-loop-types.patch`: stricter than TypeScript. The type of a reference at a loop is
  computed from the back edges once, and TypeScript keeps it for good even when it read the types
  found so far for another loop junction that was still in process. Such a type misses what a later
  turn assigns: after `t = k; k = j; j = t; if (c) k = v;` or `k = next[k];` in a loop, a variable
  can hold a value that its narrowed type excludes. The outermost junction in process
  (`get_type_at_flow_loop_label`, `FlowLoopPass`) now repeats its back edges until every junction
  read is the type it ended with, and only then are the types kept. A pass uses a junction it has
  finished again, so variables that depend on each other in a circle are no longer walked once for
  every path. After 8 passes types are only added to. An unannotated variable whose object or
  generic type still changes after 9 (`k = { rest: k }`) is refused with TS2563,
  and so is any type that still changes after 512.
  The keys of loop junctions and of `sharedFlows` now name the reduce labels in force, which end at
  the finally label they belong to: a type found on the normal way through a `finally` block used
  to answer for the way a throw or `return` takes as well. A type kept for a loop inside a
  `finally` block taints the frames that take it, because the memo's key does not name the block's
  way in. That replaces the reuse described under
  `0013`, so two upstream expectations changed.
- `0039-exact-finally-ways.patch`: `0038` named the reduce labels in force by a 64-bit hash, so two
  sequences with one hash would have taken each other's types. Each sequence met now has a number
  of its own (`id_of_reduce_labels`), kept by the number of the sequence without its last label and
  that label. Equal numbers therefore mean the same labels in the same order.
- `0040-declared-references.patch`: `Checker.declared_references` holds references whose flow is not
  followed: each has the declared type of its place, whatever a test or an assignment narrowed it
  to. The compiler fills it for the reads that it found used at a narrowing that may no longer hold,
  and checks the program again. A variable without a written type whose type follows its
  assignments is left as it is.
- `0041-declared-array-reads.patch`: a marked read of an ordinary array or tuple has the
  declared possibly-missing index-signature type, using the checker's existing
  `IncludeUndefined` rule. Unmarked reads, writes and nominal host array signatures
  retain their ordinary stage setting.

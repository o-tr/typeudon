// A replacement function that takes the match, for a held value as the pattern. Why a function
// and not a method of the class: a method's parameter of a function type has no representation.
// Why apart from the class: a function-typed parameter that no call gives a function has no
// implementer, so these are appended only to a program that calls them.
function __typeudon_regex_value_replace_fn(
  text: string,
  pattern: __typeudon_regex_RegExp,
  replacer: (match: string) => string,
): string {
  const spans = pattern.__typeudon_regex_symbol_replace_spans(text);
  let result = "";
  let next = 0;
  for (let k = 0; k + 1 < spans.length; k += 2) {
    const start = spans[k] ?? 0;
    const end = spans[k + 1] ?? 0;
    const replaced = replacer(text.slice(start, end));
    if (start >= next) {
      result += text.slice(next, start) + replaced;
      next = end;
    }
  }
  return next >= text.length ? result : result + text.slice(next);
}

function __typeudon_regex_value_replace_all_fn(
  text: string,
  pattern: __typeudon_regex_RegExp,
  replacer: (match: string) => string,
): string {
  if (!pattern.global) {
    throw new TypeError("replaceAll must be called with a global RegExp");
  }
  return __typeudon_regex_value_replace_fn(text, pattern, replacer);
}

# Contributing / コントリビュート

## Contribution license

Contributions intended for inclusion in TypeUdon must be submitted under the
license applicable to the component:

- Rust compiler: GPL-3.0-or-later with the additional permissions in
  [rust/LICENSE-EXCEPTION](rust/LICENSE-EXCEPTION).
- Node.js wrapper, TypeScript stubs and Unity importer: MPL-2.0 with the
  applicable output permissions in [NOTICE](NOTICE).

You retain your copyright. You must have authority to grant the relevant
license and permissions. In particular, GPL-only contributions without the
compiler's output permission cannot be accepted for a release relying on
that permission. Third-party code and data keep their own licenses; identify
their source, retain copyright and license notices, and agree with the
maintainer on the intended integration before inclusion.

## Developer Certificate of Origin (DCO)

Every contribution commit submitted after adoption of this policy must be
signed off under the [Developer Certificate of Origin, version 1.1](DCO)
([upstream](https://developercertificate.org/)). A sign-off certifies your
right to submit the change under the applicable license and permissions.
It is not copyright assignment, a CLA acceptance, or a cryptographic
commit signature.

Use your own name and email address:

```sh
git commit -s -m "Describe the change"
```

Git adds:

```text
Signed-off-by: Your Name <you@example.com>
```

If you forgot your own sign-off, you may use
`git commit --amend --signoff` after confirming you can make the
certification. Never add another person's certification on their behalf
without their authorization. Preserve existing sign-offs for forwarded
work and obtain each contributor's own certification for co-authored work.

For AI-assisted or automated changes, a human submitter must review the
content, verify the necessary rights and personally certify it. A bot or
AI's sign-off is not a substitute. Maintainers must verify and preserve
the required sign-offs when merging or squashing contributions, including
their own contributions. Sign-offs may be retained and redistributed as
described in the DCO even if a public release does not carry the full
contribution history. No retroactive or proxy sign-offs are required for
commits submitted before adoption of this policy.

## Contributor License Agreement (CLA)

Read [CLA.md](CLA.md), version 1.0. In addition to the DCO, each contributor
who grants rights in a submission (or an authorized representative) must
explicitly accept the CLA before inclusion. A contributor retains copyright;
the CLA grants non-exclusive copyright and limited patent permissions to
maintain the project, change its open-source licensing and preserve its
output permissions. It does not authorize proprietary relicensing of the
compiler.

In the contribution discussion, personally post the following statement,
and include the link to the exact CLA revision you read:

```text
I have read and agree to the TypeUdon Contributor License Agreement, version 1.0,
at [link to the exact CLA revision]. I have the authority to grant its
permissions for my contributions in this submission.
```

An existing documented acceptance may be reused only if the maintainer
can verify that it covers the submitted work and the applicable agreement
version. Employer-owned or corporate contributions require an authorized
representative's acceptance and confirmation of authority; arrange any
necessary identity verification privately. A DCO trailer, an unchecked or
checked template box alone, a bot comment or a maintainer's approval is
not the contributor's CLA acceptance.

Maintainers must record the agreement version and revision, contributor
identity, acceptance reference and scope before merging. This is a manual
review requirement. The adoption of these files is not evidence of consent
by past contributors, and no existing contributor's license is changed by
this policy alone. Contributions already included before adoption must be
reviewed separately if additional permissions are needed.

## 日本語での概要

Rustコンパイラへの変更はGPL-3.0-or-laterと生成物・組み込みデータに
関する追加許諾の下で提出してください。Node.jsラッパー、TypeScript
スタブ、Unity ImporterはMPL-2.0を維持します。第三者の著作物の
ライセンスと帰属表示は保持してください。

本方針の採用後に提出する各コミットはDCO v1.1に基づく
`Signed-off-by` が必要です。AI支援の変更も、人間の提出者自身が内容と
権利関係を確認して署名してください。DCOとは別に、CLAの対象となる
各権利者本人または正当な代理人の明示的な同意が必要です。

CLAは著作権譲渡ではなく、OSSライセンスの変更と生成物例外の維持等に
必要な非独占の許諾です。コンパイラ自体のプロプライエタリな再ライセンス
には別途許諾が必要です。採用前の寄稿に遡って同意や署名があったものと
みなすことはありません。

# Contributing

Questions, bug reports, independent reproductions and focused pull requests are
welcome. Discuss substantial architecture changes or costly hardware experiments
in an issue before starting.

## Pull requests and review

Fork the repository, work on a branch and open a pull request against `main`.
Describe the problem, the change and the evidence supporting it.

Attilio Castano (`@attilio-castano`) maintains the project. All changes to `main`
go through pull requests, and contributions require his code-owner approval.
Maintainer-authored pull requests use an owner-only review bypass at merge time;
they still go through a pull request. New commits dismiss earlier approvals.

Pull requests check the design explorer, artifact publication, clean-source
admission and portable physical-tool host tests. The explorer publishes from
`main`. Follow the [validation guide](docs/validation.md) and report local
checks, skipped tests and remaining assumptions. Keep model, RTL and physical
evidence distinct.

## Research and artifact closeout

Follow the [workspace conventions](docs/development.md#workspace-lifecycle)
and [research workflow](docs/research/README.md#artifacts-and-closeout).
Commit the sources, procedures and conclusions needed to continue the work.
For experiments, explain what changed your understanding, including useful
negative results. Link the evidence needed to check the claim and identify
external inputs, local-only material and unresolved recovery gaps.

Leave routine outputs out of Git. Report what can be regenerated and what
still needs protection. PR approval alone does not authorize publication of
evidence or removal of local material.

## License

By intentionally submitting a contribution for inclusion, you agree to license
it under [Apache-2.0](LICENSE). You retain your copyright and must have the right
to contribute the material. Preserve existing third-party attribution and
license notices; see [NOTICE](NOTICE).

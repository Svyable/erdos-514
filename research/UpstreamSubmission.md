# Formal Conjectures upstream proof package

Upstream PR: https://github.com/google-deepmind/formal-conjectures/pull/8514
Proposed upstream statement revision:
https://github.com/Svyable/formal-conjectures/blob/b5851ba11378043b3fae310d979968902f0c774a/FormalConjectures/ErdosProblems/514.lean

The long proof stays in this repository, per the upstream contribution
policy. No formal_proof attribute may claim a Palomar entry that has not
been registered. The upstream proposal has external proof citations
while registration is pending.

The separate UpstreamChallenge.lean imports only Mathlib, with copies
of the exact problem definitions and five theorem statements. Its
deliberate proof holes are only in the challenge. UpstreamSolution.lean
uses the existing proof development, plus an explicit derivation of the
infinite-order Hayman variant from the discrete envelope. The new
definitions and exact theorem names are Comparator targets.

Reproduce:

    lake exe cache get
    lake build UpstreamSolution
    lake env lean research/UpstreamAudit.lean
    bash scripts/verify-comparator.sh comparator-upstream.json

The new exact-name CI gate must pass before this snapshot is submitted.
Earlier canonical results passed the three-kernel replay in PR #12:
https://github.com/Svyable/erdos-514/actions/runs/47647820285

The registry's instructions:
https://palomar-registry.org/how-to-submit
https://submit.palomar-registry.org/

Once the new gate passes and the metadata has been checked, the
responsible maintainer should use the public GitHub commit's full SHA,
repository Svyable/erdos-514, root project directory, configuration
comparator-upstream.json, and formalization metadata
formalization-upstream.yaml. The metadata explicitly distinguishes
historical results from the cardinal extension. The submission form
requires GitHub authentication and a personal declaration of the
submitter's relationship to the formalization. No registration or
authorization is claimed here. Use the actual resulting registry URL
only after entry registration, then add formal_proof attributes to the
upstream declarations covered by that entry. Upstream maintainers may
prefer to separate the cardinal variant into its own contribution.

This is preparation, not a registry acceptance, peer review, or
statement that DeepMind has merged the PR.

# Registry intake preflight for the 514(ii) length theorem

Status: unconditional Lean theorem verified in PR74, final exact Comparator replay PR75 in progress when this note was written. This is an intake preparation branch, not an assertion of Palomar acceptance.

## Fixed mathematical scope

`Erdos514.LengthPublication.length_variant` asserts a single unit-speed escaping curve for each transcendental entire function, with superpolynomial growth and simultaneous total-disk length little-o of every positive power of the maximum modulus. The source question is open-ended; this is a precise affirmative quantitative variant. The full general Lewis–Rossi–Weitsman subharmonic theorem is not claimed. The old root Comparator and its upstream submission remain separate.

## New intake constraints

Source: https://palomar-registry.org/how-to-submit and https://github.com/PalomarRegistry/PalomarSubmission#lean-source-requirements

* Every tracked ordinary Lean source in the submitted snapshot, including unused research files and contained packages, must use the module system and be <=10000 lines. Lakefile.lean is exempt only from the module header. The current PR75 experiment contains legacy non-module files (at least TauL15, TauL15End, LengthStatement, LengthChallenge and LengthSolution); the root imported Riemann mapping port also uses legacy syntax. These are genuine blockers, not reasons to hide files from the scanner.
* The proof package currently references root source files via srcDir = "../..". PR75's test stages byte-identical copies into a temporary project for sandbox visibility. A successful staged replay is not proof that the original nested layout will work in Palomar. Prepare a contained self-sufficient project or a supported local path dependency, with a committed manifest, then replay that exact layout.
* The Challenge should be self-contained except for allowlisted dependencies. Inline the short independent definitions from LengthStatement into Challenge and Solution (or confirm the registry's handling of shared statement modules); compare all five definitions and the theorem.
* Verify immutable full 40-character Git SHA directly in Git or GitHub. Connector hashes longer than 40 characters must not be truncated or entered into intake.
* The Tau Ceti dependency must resolve to the immutable 40-character release commit in the selected manifest. Check registry's current dependency policy, including qualified statement imports; the Challenge requires Mathlib alone.
* Registry uses its own independent-checker versions and mechanical review; author CI is not a substitute. No claim of acceptance.

## Proposed submission fields after gates pass

Repository: https://github.com/Svyable/erdos-514
Project path: experiments/tauceti-l15 (or the final self-contained replacement)
Comparator: experiments/tauceti-l15/comparator-length.json
Metadata: experiments/tauceti-l15/formalization.yaml
Commit: final verified public 40-character Git SHA, not the moving branch.
Submission form: https://submit.palomar-registry.org/

The maintainer must personally declare the relationship to the substantive formalization and authorize registration. Preserve the returned private status URL. No registry ID has been issued. Do not attach a Palomar formal_proof attribute upstream until a registry entry actually matches the theorem and bridge.

## Gates

1. Resolve PR75 exact independent replay.
2. Module-port the selected proof closure and audit the complete submitted repository source surface. Preserve attribution and theorem statements, no admissions.
3. Re-run exact self-contained package Comparator and standard-axiom check.
4. Validate metadata and immutable snapshot; update review notes with actual evidence.
5. Submit the fixed snapshot and, once registered, update the DeepMind upstream theorem with a matching pinned citation and registry entry.

No mathematical hypotheses have been added. The registry intake work is a separate packaging task; the proved theorem is not downgraded to a conditional result by these logistical constraints.

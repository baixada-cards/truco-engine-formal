#!/usr/bin/env python3
"""Guard the reviewed validator and match translations at the candidate revision.

This is a source gate for a manual translation, not a general Rust frontend.
The Rust inputs are fingerprinted in full, including the checks and helper
functions that normalization, reachability, and match loading depend on. The
corresponding Lean models are separately fingerprinted so an update to either
side requires an explicit review of the correspondence. The kernel proves
that those models equal the Lean validator on typed normalized states; JSON
and the mapping from arbitrary Rust values into this representation remain a
separate boundary.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "truco-engine/crates/truco-engine/src"

# Candidate revision is fixed by the review target.
SOURCE_HASHES = {
    "api.rs": "db540a93c71bec86655eb32583abe5569b9ad52c182b4f419c66a9e901bad8b7",
    "engine_types.rs": "5ac5e5a174ff01caefb4d72ec45c398296fcc7ab88f2238a64564959800986ab",
    "validation.rs": "4e31f4c925bf84a7af5480d8f78519494ac17c00b09d98b34fd296c71770e519",
    "match_types.rs": "4fc024ffaaa471a251b0f47e33458e7c083ccdd080900344b9e3475275740d99",
    "game_match.rs": "4659a63c75ed399f7612ed79673d15bd610ec821509ca3e4c6c98db62fa26550",
}
MODEL_HASHES = {
    "Truco/RustImport.lean": "eb779ef63aebfdc1e64f8c447f70bf291dad96f911a8e73a9b7732d634d50893",
    "Truco/RustMatch.lean": "2781244e971114e975c02c4192cd8582ef1110d8259fc9bc0b1aeb79f93b0711",
    "Truco/RustTransitionModel.lean": "235fbbc8f649e018e85b9d1d3016be4fcca988c7fb69d49383943355d85fd119",
    "Truco/RustMatchModel.lean": "f7a13b453bb7d701a3d7d779b5e1bf02832a893fed2af0a1d0ce6e93c5652c9f",
    "Truco/CachedReplay.lean": "7ac98e466fc9c8c614a3d1e8baaf531cea42866d72ba4275cfb83b27212acd36",
    "Truco/RustOffers.lean": "7ab54f5a61d1735d736aa40f1f4d4c999245edeca2c5f5f822337c29714f62aa",
    "Truco/RustNormalize.lean": "81651217ea02dd9a28a53b320dabaf18d634866f16f57769d1bfb6462080fbac",
    "Truco/ValidatorEquivalence.lean": "b22950efd52d9a6cbb27432bc27df41cd9bbb2706867df28cbe44c328be49aaa",
}


def check(directory: Path, hashes: dict[str, str]) -> None:
    for name, expected in hashes.items():
        path = directory / name
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"{path} changed; review the Rust/Lean translation together")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE, help="Rust crate source directory")
    args = parser.parse_args()
    check(args.source, SOURCE_HASHES)
    check(HERE, MODEL_HASHES)
    print("Reviewed validator source and Lean model fingerprints match.")


if __name__ == "__main__":
    main()

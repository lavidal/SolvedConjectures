"""Pytest regression suite for brazitikos-pandis-real-exponent-exponential-moment."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import verify


def test_exact_algebraic_identities() -> None:
    verify.verify_exact_algebraic_identities()


def test_cross_method_consistency() -> None:
    verify.verify_cross_method_consistency()


def test_lemma_1() -> None:
    verify.verify_lemma_1()


def test_lemmas_2_3_4() -> None:
    verify.verify_lemmas_2_3_4()


def test_lemma_5() -> None:
    verify.verify_lemma_5()


def test_theorem_1_cases() -> None:
    verify.verify_theorem_1_cases()


def test_negative_controls() -> None:
    verify.verify_negative_controls()

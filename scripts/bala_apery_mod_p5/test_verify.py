"""Pytest suite for Bala Apéry mod p^5 supercongruences and A357567 Conj 4 disproof."""

from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(__file__))

import verify as v


def test_apery_initial_values() -> None:
    assert [v.apery_A(n) for n in range(6)] == [1, 5, 73, 1445, 33001, 819005]
    assert [v.apery_B(n) for n in range(6)] == [1, 3, 19, 147, 1251, 11253]


def test_lemma_1_dual_B() -> None:
    assert v.verify_lemma_1_dual_B(25) > 0


def test_lemma_2_harmonic() -> None:
    assert v.verify_lemma_2_harmonic(v.primes_up_to(47)) > 0


def test_lemma_3_central_binom() -> None:
    assert v.verify_lemma_3_central_binom(v.primes_up_to(47)) > 0


def test_lemma_4_gx_identities() -> None:
    assert v.verify_lemma_4_gx_identities(v.primes_up_to(47)) > 0


def test_theorem_1_master() -> None:
    assert v.verify_theorem_1_master(v.primes_up_to(47)) > 0


def test_corollary_2_bala_table() -> None:
    assert v.verify_corollary_2_bala_table(v.primes_up_to(47)) > 0


def test_theorem_3_disproof() -> None:
    assert v.verify_theorem_3_disproof() > 0


def test_theorem_4_characterization() -> None:
    assert v.verify_theorem_4_characterization() > 0


def test_negative_controls() -> None:
    assert v.verify_negative_controls() > 0

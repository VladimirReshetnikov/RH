import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalResidueTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadTensorEnergy

/-! # Multiplying a positive kernel by a signed Gram matrix

Absorb the second Gram factor into the vector test by taking tensor
products. This works without changing the rational metric. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteGramEnergy (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram
  (dot subst_dot tensor tensor_dot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorAt (W K : PTm 3) (V : ZB3) (J z y v i j : PTm n) :=
  ZT.eq (ZT.ofNat (inst3 W i j z)) (ZT.ofNat (inst3 K i j y) * dot V V J i j v v)

def factorRow (W K : PTm 3) (V : ZB3) (N J z y v i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ factorAt W K V (Syn.shift J) (Syn.shift z)
    (Syn.shift y) (Syn.shift v) (Syn.shift i) (var 0))

def factor (W K : PTm 3) (V : ZB3) (N J z y v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ factorRow W K V (Syn.shift N) (Syn.shift J)
    (Syn.shift z) (Syn.shift y) (Syn.shift v) (var 0))

ipra_subst factorAt [ZT.subst_eq,ZT.subst_ofNat,ZT.subst_mul,subst_dot]
ipra_subst factorRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst factor [Syn.subst_shift,Syn.shift_subst]

variable {W K : PTm 3} {V A B : ZB3} {F : PTm 2} {N J z y v i j G m D x L r u : PTm n}

theorem factor_at (f : Γ ⊢[PRAAx] factor W K V N J z y v)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] factorAt W K V J z y v i j := by
  have row : Γ ⊢[PRAAx] factorRow W K V N J z y v i := by
    ipra_elim f at i with [hi] using [factor,subst_factorRow]
  ipra_elim row at j with [hj] using [factorRow,subst_factorAt]

theorem factor_symmetric
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] gram K F G m D N x y)
    (f : Γ ⊢[PRAAx] factor W K V N J z y v)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst3 W i j z ≐ inst3 W j i z := by
  apply deriveNat
  rw [← ZT.toZ_ofNat,← ZT.toZ_ofNat,ZT.toZ_eq (factor_at f hi hj),ZT.toZ_eq (factor_at f hj hi),
    ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (gram_symmetric gs gp h hi hj),
    LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram.flip]

theorem test_at (t : Γ ⊢[PRAAx] tests A B W N L z r u)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] testEntry A B W L z r u i j := by
  have row : Γ ⊢[PRAAx] testRow A B W N L z r u i := by
    ipra_elim t at i with [hi] using [tests,subst_testRow]
  ipra_elim row at j with [hj] using [testRow,subst_testEntry]

theorem tensor_tests (hJ : Γ ⊢[PRAAx] le one J)
    (f : Γ ⊢[PRAAx] factor W K V N J z y v)
    (t : Γ ⊢[PRAAx] tests A B W N L z r u) :
    Γ ⊢[PRAAx] tests (tensor V A) B K N (L*J) y (pairT J (pairT v r)) u := by
  unfold tests testRow
  ipra_enter [hi,hj] with [hJ,f,t] using [subst_testEntry,subst_factor,subst_tests]
  have a := test_at t hi hj
  apply ZT.derive
  rw [ZT.toZ_eq a,ZT.toZ_mul,ZT.toZ_eq (factor_at f hi hj),ZT.toZ_mul,ZT.toZ_mul,
    tensor_dot _ _ _ _ _ _ _ _ (Common.pos_of_one_le hJ),_root_.mul_assoc]

#print axioms factor_symmetric
#print axioms tensor_tests

end LeanProofs.IPRA.Analysis.RationalNaturalKernel

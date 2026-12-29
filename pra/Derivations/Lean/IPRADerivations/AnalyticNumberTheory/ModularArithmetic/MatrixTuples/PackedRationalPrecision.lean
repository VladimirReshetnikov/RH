import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalEntries
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReduction
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeightPrecision

/-! # Compatibility of local matrix residues across precisions

Reduction from p^k to p^j commutes with packing when j ≤ k.
The least-residue lift of the mod-p matrix and the actual higher
precision matrix therefore agree after reduction to p. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open ExponentialScalar (scalar_residue_precision)
open GaussianPolynomialDeterminantTerms (cell)
open RationalMatrixAlgebra (integralRect subst_integralRect integralRect_at)
open RationalPrimeDivisibility (scalarResidue scalar_residue_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p j k A m d r c : PTm n}

theorem localPack_precision (hp : Γ ⊢[PRAAx] prime p) (hjk : Γ ⊢[PRAAx] le j k)
    (ha : Γ ⊢[PRAAx] integralRect p A m d) :
    Γ ⊢[PRAAx] changeBase (pw p k) (pw p j) m d (localPack p k m d A) ≐
      localPack p j m d A := by
  have h := pw_one_le (le_trans Common.one_le_two hp.andE₁) j
  refine ext h (changeBase_lt _ _ _ _ h) (localPack_lt j m d A hp) ?_
  unfold agree sameColumn
  ipra_enter [hc,hr] with [hp,hjk,ha,h] using [Fermat.subst_prime,subst_integralRect,subst_entry,
    subst_changeBase,subst_localPack,subst_ap2]
  exact ipra_chain [changeBase_at _ _ h hr hc, rem_of_eq (localPack_at _ _ hp hr hc),
    scalar_residue_precision _ _ _ _ hp hjk (integralRect_at ha hr hc),
    rem_of_lt (Common.pos_of_one_le h) (scalar_residue_lt _ _ _ hp),
    ← localPack_at _ _ hp hr hc]

theorem localPack_one_lt (m d A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (localPack p one m d A) (size p m d) := by
  have h := localPack_lt one m d A hp
  ipra_rw [pw_one p] at h using [subst_size]
  exact h

theorem localPack_one_at (A : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] entry p m (localPack p one m d A) r c ≐ scalarResidue p one (cell A r c) := by
  have h := localPack_at one A hp hr hc
  ipra_rw [pw_one p] at h using [subst_entry]
  exact h

theorem localPack_mod_prime (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] integralRect p A m d) :
    Γ ⊢[PRAAx] changeBase (pw p k) p m d (localPack p k m d A) ≐ localPack p one m d A := by
  have h := localPack_precision hp hk ha
  ipra_rw [pw_one p] at h using [subst_changeBase]
  exact h

theorem localPack_lift_mod_prime (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] integralRect p A m d) :
    Γ ⊢[PRAAx] changeBase (pw p k) p m d (changeBase p (pw p k) m d (localPack p one m d A)) ≐
      changeBase (pw p k) p m d (localPack p k m d A) :=
  (changeBase_section (le_trans Common.one_le_two hp.andE₁) (le_base_pw hk)
    (localPack_one_lt m d A hp)).eqTrans (localPack_mod_prime hp hk ha).eqSymm

#print axioms localPack_precision
#print axioms localPack_one_lt
#print axioms localPack_one_at
#print axioms localPack_mod_prime
#print axioms localPack_lift_mod_prime

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

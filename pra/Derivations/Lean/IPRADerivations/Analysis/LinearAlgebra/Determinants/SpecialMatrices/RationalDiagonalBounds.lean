import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.RationalDiagonalDeterminant
import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Core.IntegerBounds
import IPRADerivations.Core.LogicTactics

/-! # Bounds for a diagonal determinant from its list of entries

Signed lower estimates of prime valuations add at a common scale. Independent
rational bounds on the absolute values multiply, even when the product is
normalized. Both estimates include the empty diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalDiagonalBounds

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product qone_bounded)
open RationalArithmetic (multiply)
open RationalDiagonalDeterminant (diagonalValuation diagonal_determinant
  diagonal_determinant_valuation)
open RationalDiagonalMatrix (diagonal diagonalProduct nonzeroEntries factorBody factor_body_at)
open RationalFiniteProduct (product_zero product_succ)
open RationalGaussianEmbedding (embed embed_one embed_equal embed_congr embed_multiply)
open RationalPrimeValuation (nonzero nonzero_iff_of_rationalEq value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorValues (u : ZB) (p q m S y : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  zle (u.val (var 0) (Syn.shift y))
    (ZT.ofNat (Syn.shift S)*value (Syn.shift p) (entry (Syn.shift q) (var 0))))
ipra_subst factorValues [ZT.subst_zle, ZB.subst_val]

private def valuePrefix (u : ZB) (p q m S y : PTm n) :=
  zle (u.sum m y) (ZT.ofNat S*diagonalValuation p q m)
ipra_subst valuePrefix [ZT.subst_zle, ZB.subst_sum]

theorem sum_factor_values (u : ZB) (p q m S y : PTm n)
    (localValues : Γ ⊢[PRAAx] factorValues u p q m S y) :
    Γ ⊢[PRAAx] zle (u.sum m y) (ZT.ofNat S*diagonalValuation p q m) := by
  change Γ ⊢[PRAAx] valuePrefix u p q m S y
  ipra_induct_upto m (le_QF _ _) using [subst_valuePrefix]
  · unfold valuePrefix
    refine zle_of_comb 0 ?_ (by znn)
    ipra_close [diagonalValuation, ZB.toZ_sum_zero]
  ipra_step [ih, hi] using [subst_valuePrefix]
  exact add_row _ _ _ _ _ _ ih (localValues.allOpen.wk2.impE hi)
where
  add_row {n : ℕ} {Γ : List (Fm PTm n)} (u : ZB) (p q i S y : PTm n)
      (ih : Γ ⊢[PRAAx] valuePrefix u p q i S y)
      (term : Γ ⊢[PRAAx] zle (u.val i y) (ZT.ofNat S * value p (entry q i))) :
      Γ ⊢[PRAAx] valuePrefix u p q (succ i) S y := by
    unfold valuePrefix at ih ⊢
    ipra_zle [diagonalValuation, ZB.toZ_sum_succ] zsl ih + zsl term with
      𝔞 S * ZT.toZ_eq (RationalDiagonalDeterminant.value_body_at (Γ := Γ) p q i)

theorem valuation_of_rows (u : ZB) (p q m S y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (localValues : Γ ⊢[PRAAx] factorValues u p q m S y) :
    Γ ⊢[PRAAx] zle (u.sum m y) (ZT.ofNat S*value p (determinant (diagonal q m) m)) := by
  have e := diagonal_determinant_valuation p q m hp hs
  ipra_zle zsl (sum_factor_values _ _ _ _ _ _ localValues) with 𝔞 S * ZT.toZ_eq e.andE₂

theorem product_nonzero (S m : PTm n) (hs : Γ ⊢[PRAAx] nonzeroEntries S m) :
    Γ ⊢[PRAAx] nonzero (diagonalProduct S m) := by
  apply RationalProductBounds.nonzero_product factorBody m S
  simpa only [factor_body_at, nonzeroEntries] using hs

theorem determinant_nonzero (S m : PTm n) (hs : Γ ⊢[PRAAx] nonzeroEntries S m) :
    Γ ⊢[PRAAx] nonzero (determinant (diagonal S m) m) :=
  (nonzero_iff_of_rationalEq (diagonal_determinant S m)).iffMpr (product_nonzero S m hs)

theorem factor_cap (q z U V X Y : PTm n)
    (hv : Γ ⊢[PRAAx] le one V) (hy : Γ ⊢[PRAAx] le one Y)
    (hq : Γ ⊢[PRAAx] bounded (embed q) U V) (hz : Γ ⊢[PRAAx] bounded (embed z) X Y) :
    Γ ⊢[PRAAx] bounded (embed (multiply q z)) (U*X) (V*Y) :=
  bound_congr (embed_multiply q z).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hv hy hq hz)

def capProduct (U m : PTm n) := ap2 (prodF factorBody) m U

def factorCaps (S U V m : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  le one (entry (Syn.shift V) (var 0)) ⋏ bounded (embed (entry (Syn.shift S) (var 0)))
    (entry (Syn.shift U) (var 0)) (entry (Syn.shift V) (var 0)))

private def capLaw (S U V m : PTm n) := le one (capProduct V m) ⋏
  bounded (embed (diagonalProduct S m)) (capProduct U m) (capProduct V m)

ipra_subst [capProduct, factorCaps, capLaw]

private theorem cap_step (U i : PTm n) :
    Γ ⊢[PRAAx] capProduct U (succ i) ≐ capProduct U i * entry U i := by
  rw [← factor_body_at]
  exact prod_succ factorBody i U

theorem finite_cap (S U V m : PTm n) (caps : Γ ⊢[PRAAx] factorCaps S U V m) :
    Γ ⊢[PRAAx] le one (capProduct V m) ⋏
      bounded (embed (diagonalProduct S m)) (capProduct U m) (capProduct V m) := by
  change Γ ⊢[PRAAx] capLaw S U V m
  ipra_induct_upto m (⟨le_QF _ _,le_QF _ _⟩) using [subst_capLaw]
  · exact .andI (le_congr (.eqRefl _) (prod_zero factorBody V).eqSymm (le_refl one))
      (bound_congr ((embed_congr (product_zero factorBody S)).eqTrans embed_one).eqSymm
        (prod_zero factorBody U).eqSymm (prod_zero factorBody V).eqSymm qone_bounded)
  ipra_step [ih, hi] using [subst_capLaw]
  ipra_scope i _ Δ shifting [S, U, V]
  have oneStep := caps.allOpen.wk2.impE hi
  have d := product_succ (Γ := Δ) factorBody i S'
  rw [factor_body_at] at d
  exact .andI (le_congr (.eqRefl _) (cap_step V' i).eqSymm
      (Common.one_le_mul _ _ ih.andE₁ oneStep.andE₁))
    (bound_congr (embed_congr d).eqSymm (cap_step U' i).eqSymm (cap_step V' i).eqSymm
      (factor_cap _ _ _ _ _ _ ih.andE₁ oneStep.andE₁ ih.andE₂ oneStep.andE₂))

theorem determinant_cap (S U V m : PTm n) (caps : Γ ⊢[PRAAx] factorCaps S U V m) :
    Γ ⊢[PRAAx] bounded (embed (determinant (diagonal S m) m)) (capProduct U m) (capProduct V m) :=
  bound_congr (embed_equal _ _ (diagonal_determinant S m)).eqSymm (.eqRefl _) (.eqRefl _)
    (finite_cap S U V m caps).andE₂

#print axioms sum_factor_values
#print axioms valuation_of_rows
#print axioms product_nonzero
#print axioms determinant_nonzero
#print axioms factor_cap
#print axioms finite_cap
#print axioms determinant_cap

end LeanProofs.IPRA.Analysis.RationalDiagonalBounds

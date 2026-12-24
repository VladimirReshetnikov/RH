import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalOrderCeiling
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder
import IPRADerivations.Core.IntegerEquality
import IPRADerivations.Core.OrderTactics

/-! # Natural numerators at a common rational scale

Every multiple of the decoded denominator gives a natural numerator
for a nonnegative rational. Comparing products at the same positive
scale then reduces to comparing products of the numerators. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalCommonScale

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.OrderTactics (one_le_of_mul_right)
open GaussianRationalMetric (comparison_to_cleared)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply represents)
open RationalDivision (positive positive_nonzero)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderCeiling (abs_numerator_of_sign)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero nonneg_part_represents)
open RationalRepresentations (scalar_congr scalar_rescale represents_multiply)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D X Y a b : PTm n}

/-- The absolute numerator of X rescaled to a multiple D of its denominator. -/
def natPart (D X : PTm n) := zabs (numeratorOf X) * quo D (denominatorOf X)

theorem subst_natPart {m : ℕ} (σ : Fin n → PTm m) (D X : PTm n) :
    Syn.subst σ (natPart D X) = natPart (Syn.subst σ D) (Syn.subst σ X) := by
  simp only [natPart,LeanProofs.IPRA.PTm.subst_mul,subst_zabs,subst_numeratorOf,subst_denominatorOf,
    quo,subst_ap2]

theorem natPart_represents (hd : Γ ⊢[PRAAx] dvd (denominatorOf X) D)
    (hx : Γ ⊢[PRAAx] rationalLE scalarZero X) :
    Γ ⊢[PRAAx] represents X (ZT.ofNat (natPart D X)) D := by
  have e := abs_numerator_of_sign X (nonneg_num_of_rationalLE_zero hx)
  have orig : Γ ⊢[PRAAx] represents X (ZT.ofNat (zabs (numeratorOf X))) (denominatorOf X) :=
    scalar_congr (.eqRefl X) (ZT.ofNat_congr e.eqSymm) (.eqRefl _) (nonneg_part_represents hx)
  refine scalar_congr (.eqRefl X) ?_ (factor_of_dvd hd).eqSymm
    (scalar_rescale X _ _ (quo D (denominatorOf X)) orig)
  ipra_lc [natPart]

theorem natPart_positive (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] dvd (denominatorOf X) D) (hp : Γ ⊢[PRAAx] positive X) :
    Γ ⊢[PRAAx] le one (natPart D X) :=
  Common.one_le_mul _ _ (positive_nonzero hp)
    (one_le_of_mul_right (le_congr (.eqRefl _) (factor_of_dvd hd) hD))

theorem numerator_le (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] represents X (ZT.ofNat a) D)
    (hy : Γ ⊢[PRAAx] represents Y (ZT.ofNat b) D) (h : Γ ⊢[PRAAx] rationalLE X Y) :
    Γ ⊢[PRAAx] le a b :=
  Common.mul_cancel_le hD (le_congr (.eqRefl _) (mul_comm b D)
    (comparison_to_cleared X Y a b D D hx hy h))

theorem product_represents {E : PTm n}
    (hx : Γ ⊢[PRAAx] represents X (ZT.ofNat a) D)
    (hy : Γ ⊢[PRAAx] represents Y (ZT.ofNat b) E) :
    Γ ⊢[PRAAx] represents (multiply X Y) (ZT.ofNat (a*b)) (D*E) := by
  refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) (represents_multiply _ _ _ _ _ _ hx hy)
  ipra_lc

theorem product_le {Z W c d : PTm n} (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] represents X (ZT.ofNat a) D)
    (hy : Γ ⊢[PRAAx] represents Y (ZT.ofNat b) D)
    (hz : Γ ⊢[PRAAx] represents Z (ZT.ofNat c) D)
    (hw : Γ ⊢[PRAAx] represents W (ZT.ofNat d) D)
    (h : Γ ⊢[PRAAx] rationalLE (multiply X Y) (multiply Z W)) :
    Γ ⊢[PRAAx] le (a*b) (c*d) :=
  numerator_le (Common.one_le_mul D D hD hD)
    (product_represents hx hy) (product_represents hz hw) h

#print axioms subst_natPart
#print axioms natPart_represents
#print axioms natPart_positive
#print axioms numerator_le
#print axioms product_represents
#print axioms product_le

end LeanProofs.IPRA.Analysis.RationalCommonScale

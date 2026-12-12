import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDistinctSamples
import IPRADerivations.Foundations.RadixUniqueness

/-! Enumerate the centered box [-R,R]^N by the digits of a
word in base 2R+1. Every word gives an integral column. Equality
of the rational entries recovers every digit and hence the word. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open SourceCoefficientReductionSignedScalar (signed signed_canonical signed_congr signed_add subst_signed)
open SpreadNeighborCodeBound (limit subst_limit)
open SpreadNeighborColumn (integral)
open SpreadNeighborCancellation (equal subst_equal at_entry)
open SpreadNeighborIntegral (subst_integer)
open SpreadNeighborDiscriminantScalar (integer_signed)
open SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def base (R : PTm n) := succ (two*R)
def edge (R w i : PTm n) := signed (digit (base R) w i) R

def row : PTm 2 := limit one (edge (fstT (var 1)) (sndT (var 1)) (var 0))
def vector (R N w : PTm n) := sequence row N (pairT R w)

ipra_subst base
ipra_subst edge [subst_signed,subst_digit,subst_base]
ipra_subst vector [subst_sequence]

variable {R N i u v : PTm n}

theorem at_zero (R w : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (vector R N w) i zero ≐ edge R w i := by
  have e : Γ ⊢[PRAAx] inst2 row i (pairT R w) ≐ limit one (edge R w i) := by
    ipra_eval [row,subst_edge,subst_limit]
  exact (entry_congr ((sequence_decode row hi).eqTrans e) (.eqRefl _)).eqTrans
    (SpreadNeighborColumn.head _)

theorem integral_vector (R N w : PTm n) :
    Γ ⊢[PRAAx] integral (vector R N w) N := by
  ipra_enter [hi] using [subst_integer,subst_cell,subst_vector]
  ipra_rw [at_zero _ _ hi] using [subst_integer]
  exact integer_signed _ _

theorem restore (a R : PTm n) :
    Γ ⊢[PRAAx] qadd (signed a R) (signed R zero) ≐ signed a zero :=
  (signed_add _ _ _ _).eqTrans (signed_congr (by ipra_ring))

theorem component (h : Γ ⊢[PRAAx] equal (vector R N u) (vector R N v) N one)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] digit (base R) u i ≐ digit (base R) v i := by
  have read (w : PTm n) := (recode_congr (at_zero R w hi)).eqTrans
    (recode_eq _ (signed_canonical _ _))
  have e := (read u).eqSymm.eqTrans
    ((at_entry h hi (show Γ ⊢[PRAAx] lt zero one from le_refl one)).eqTrans (read v))
  exact SpreadNeighborSignedSquare.injective ((restore _ R).eqSymm.eqTrans
    ((qadd_congr e (.eqRefl _)).eqTrans (restore _ R)))

theorem unique (hu : Γ ⊢[PRAAx] lt u (pw (base R) N))
    (hv : Γ ⊢[PRAAx] lt v (pw (base R) N))
    (h : Γ ⊢[PRAAx] equal (vector R N u) (vector R N v) N one) :
    Γ ⊢[PRAAx] u ≐ v := by
  have hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift (base R)) (Syn.shift u) (var 0) ≐
        digit (Syn.shift (base R)) (Syn.shift v) (var 0)) := by
    ipra_enter [hi] with [h] using [subst_vector,subst_base,subst_equal,subst_digit]
    exact component h hi
  exact eq_of_digits _ _ _ _ (Common.one_le_succ _) hu hv (hs.allOpen.wk.impE Prf.hyp0)

#print axioms integral_vector
#print axioms unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

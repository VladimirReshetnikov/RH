import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarColumnSelection
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramUnitPilot

/-! The zero word is increasing at width one. At a singleton source the
minor follows the scalar pilot exactly, at every precision. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (ofGaussian_canonical)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open TerminalRowIncreasing (increasingWordBit increasing_word_bit_reflection increasingRows increasingFrom)
open TerminalRowMinor (rowMinor row_minor_at)
open TerminalRowMultiplicity (digitRows digit_rows_at)
open TerminalReferenceGram (minorPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_increasing (b m : PTm n) (hm : Γ ⊢[PRAAx] m ≐ one) :
    Γ ⊢[PRAAx] increasingWordBit b m zero ≐ one := by
  refine (increasing_word_bit_reflection b m zero).andE₂.impE ?_
  unfold increasingRows increasingFrom
  ipra_enter [hi,hj] with [hm] using [subst_entry]
  ipra_scope [i,j] sh Δ shifting [m]
  have e := le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) hm hi)) (zero_le _)
  exact .botE _ (lt_zero_absurd _ (lt_congr (.eqRefl _) e hj))

theorem read_minor (Y b m B : PTm n)
    (hb : Γ ⊢[PRAAx] b ≐ one) (hm : Γ ⊢[PRAAx] m ≐ one)
    (first : Γ ⊢[PRAAx] cell Y zero zero ≐ naturalPoint B) :
    Γ ⊢[PRAAx] cell (rowMinor Y (digitRows b m zero) m) zero zero ≐ naturalPoint B := by
  have bp := le_congr (.eqRefl _) hb.eqSymm (le_refl one)
  have hi : Γ ⊢[PRAAx] lt zero m := le_congr (.eqRefl _) hm.eqSymm (le_refl one)
  have d := (div_mod_at (x := quo zero (pw b zero)) (Common.pos_of_one_le bp)).andE₂
  have e := le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) hb d)) (zero_le _)
  have idx := (digit_rows_at b zero hi).eqTrans e
  exact (row_minor_at Y _ hi hi).eqTrans
    ((recode_congr ((cell_congr (.eqRefl _) idx (.eqRefl _)).eqTrans first)).eqTrans
      (recode_eq _ (ofGaussian_canonical _ _ (le_refl one))))

theorem pilot_follows (Y b m B : PTm n)
    (hb : Γ ⊢[PRAAx] b ≐ one) (hm : Γ ⊢[PRAAx] m ≐ one)
    (pos : Γ ⊢[PRAAx] le one B)
    (first : Γ ⊢[PRAAx] cell Y zero zero ≐ naturalPoint B) :
    Γ ⊢[PRAAx] follows Y b m zero (unitPilot B) := by
  have bp := le_congr (.eqRefl _) hb.eqSymm (le_refl one)
  have e := (read_minor Y b m B hb hm first).eqTrans (pilot_entry B).eqSymm
  exact .andI (pw_one_le bp m) (.andI (word_increasing b m hm)
    (.andI (pilot_regular B m hm pos)
      (single_distance _ _ _ (minorPrecision (unitPilot B) m) hm (Common.one_le_succ _) e)))

#print axioms word_increasing
#print axioms read_minor
#print axioms pilot_follows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

namespace LeanProofs.IPRA.Analysis.GaussianGramEstimates

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
  (word_increasing read_minor pilot_follows)

end LeanProofs.IPRA.Analysis.GaussianGramEstimates

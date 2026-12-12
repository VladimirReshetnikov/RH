import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveWeightRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueReindex

/-! Positive type of the actual integer reference weights. The
vector is the real and imaginary parts of the row Gram matrix,
interleaved after clearing the original Gaussian panel. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveInteger

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse bounded_left_inverse_at)
open SpreadGramEntries (Coordinates)
open SpreadTranslatedUnitary (action recorded)
open SpreadPositiveGram (dot)
open SpreadPositiveVector (columns payload vector_at)
open SpreadPositiveWeight (coefficient coefficient_read)
open SpreadPositiveType (positive_type)
open SpreadRealTrace (reads change_read)
open SpreadPairingFlat (real_product)
open SpreadResidueReindex (translations)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unique (q D : PTm n) (a b : ZT n)
    (ha : Γ ⊢[PRAAx] reads q a D) (hb : Γ ⊢[PRAAx] reads q b D) :
    Γ ⊢[PRAAx] ZT.eq a b := by
  apply RationalNormalForm.positive_integer_cancel (denominatorOf (fstT q)) _ _ (RationalArgmin.denominator_positive _)
  apply ZT.derive
  have ea := ZT.toZ_eq ha
  have eb := ZT.toZ_eq hb
  simp only [ZT.toZ_mul,ZT.toZ_ofNat] at ea eb ⊢
  linear_combination ea-eb

theorem permutations (T : PTm 3) (p inv U : PTm 2) (G L d y : PTm n)
    (a : Γ ⊢[PRAAx] action T p inv U G L d y) :
    Γ ⊢[PRAAx] translations p inv G y := by
  unfold translations
  ipra_enter [hg]
  exact (a.allOpen.wk.impE hg).andE₁

theorem gram (X : Coordinates) (T : PTm 3) (p inv U : PTm 2) (G L d y R g h : PTm n)
    (r : Γ ⊢[PRAAx] recorded X T G L d y R)
    (a : Γ ⊢[PRAAx] action T p inv U G L d y)
    (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le one d)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) :
    let z := payload L d (pairT zero y)
    Γ ⊢[PRAAx] ZT.eq (dot (columns X) (columns X) (L*L+L*L) g h z z)
      (ZT.ofNat (inst2 (coefficient X) (inst2 p h (pairT g y)) y)) := by
  have f : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g y) := by
    have e := permutations _ _ _ _ _ _ _ _ a
    ipra_elim e at g with [hg] using [translations,subst_boundedLeftInverse]
  have hs := (bounded_left_inverse_at _ _ _ _ _ f hh).andE₁
  unfold recorded at r
  ipra_rcases r as ⟨size,target,width,hR,panel⟩
  have j := real_product _ _ _ _ _ _ _ _ _ hL (Common.one_le_mul _ _ hR hR)
    (vector_at X T G L d g _ y R panel hL hR hg)
    (vector_at X T G L d h _ y R panel hL hR hh)
  exact unique _ _ _ _ (change_read (positive_type T p inv U G L d y g h a hg hh) rfl j)
    (coefficient_read X T G L d y R _ size target width hR panel hd hs)

#print axioms gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveInteger

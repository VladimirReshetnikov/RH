import IPRADerivations.Algebra.FiniteSeries.AdditiveSupport
import IPRADerivations.Algebra.FiniteSeries.CoefficientChain
import IPRADerivations.Algebra.FiniteSeries.MatrixTaylorOrder

/-! # Apply an additive map after summing weighted Taylor substitutions -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem correction_chain (u f : PTm 2) (q D R S F P T v x : PTm n)
    (low : Γ ⊢[PRAAx] correctionOrder u q D v)
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q F P T x) :
    Γ ⊢[PRAAx] correctionOrder (coeffChain u f) q F (pairT v x) := by
  unfold correctionOrder
  ipra_enter [hi] with [hom,low] using [subst_coeffHom,subst_inst2,subst_coeffZero,subst_correctionOrder]
  ipra_specialize low at (var 0) as hz with [hi] using [correctionOrder,subst_inst2,subst_coeffZero]
  refine (coeff_chain_at u f _ _ _).eqTrans ?_
  exact (congrInst2 f hz (.eqRefl _)).eqTrans hom.andE₁

def observedSum (g u : PTm 2) (q F P T d L M H W y v : PTm n) :=
  let N := wordLength d L
  jetMap g N y (weightedSum (matrixTaylorBody u) q F N H W (tripleData q F P T d L M v))
omit [Coefficients] in
ipra_subst observedSum [subst_jetMap,subst_weightedSum,subst_tripleData,subst_wordLength]

theorem return_support (g u : PTm 2) (q F D P T d L M H W y v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (lin : Γ ⊢[PRAAx] additiveReduction g q F q D y)
    (low : Γ ⊢[PRAAx] correctionOrder u q F v) :
    let N := wordLength d L
    let A := observedSum g u q F P T d L M H W y v
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q D N A ⋏
      jetVanish q D N A (wordBlock d L * two) ⋏
      (jetAdd q D N (jetZero q D N) A ≐ A) := by
  dsimp only [observedSum]
  have rows := matrix_taylor_orders u q F P T d L M v H low
  have ord := word_orders_prefix _ _ _ _ _ _ _ _ W _ rows (le_refl H)
  exact .andI (additive_map_support _ _ _ _ _ _ _ _ _ _ lin ord.andE₁)
    (.andI (additive_map_vanish _ _ _ _ _ _ _ _ _ lin ord.andE₂)
      (additive_map_normalized _ _ _ _ _ _ _ _ lin (weighted_sum_normalized _ _ _ _ _ _ _ hq)))

#print axioms correction_chain
#print axioms return_support

end LeanProofs.IPRA.Algebra.FiniteSeries

import IPRADerivations.Algebra.FiniteSeries.WordProjection
import IPRADerivations.Algebra.FiniteSeries.WordDilation

/-! # Multiply coefficient tables indexed by exponent words -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def wordProduct (d U q F R S W V : PTm n) :=
  wordProjection d U (jetMul q F R S (wordLength d U) (wordTable d U q F W) (wordTable d U q F V))
omit [Coefficients] in
ipra_subst wordProduct [subst_wordProjection,subst_jetMul,subst_wordLength,subst_wordTable]

theorem word_table_product (d U q F R S W V : PTm n) :
    Γ ⊢[PRAAx] wordTable d U q F (wordProduct d U q F R S W V) ≐
      jetMul q F R S (wordLength d U) (wordTable d U q F W) (wordTable d U q F V) := by
  have h := jet_support_mul (Γ := Γ) wordMask (pairT d U) q F R S (wordLength d U) _ _
    (word_support_closed d U) (word_table_support d U q F W) (word_table_support d U q F V)
  exact word_table_projection _ d U q F _ h

theorem word_dilation_product (d U q F R S p W V : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    let D := fun T => wordDilation q F d U p (wordTable d U q F T)
    Γ ⊢[PRAAx] D (wordProduct d U q F R S W V) ≐ jetMul q F R S (wordLength d U) (D W) (D V) := by
  dsimp only
  ipra_rw [word_table_product d U q F R S W V] using [subst_wordDilation]
  exact word_dilation_mul _ _ _ _ _ _ _ _ _ hq hF (word_table_support _ _ _ _ _)
    (word_table_support _ _ _ _ _)

#print axioms word_table_product
#print axioms word_dilation_product

end LeanProofs.IPRA.Algebra.FiniteSeries

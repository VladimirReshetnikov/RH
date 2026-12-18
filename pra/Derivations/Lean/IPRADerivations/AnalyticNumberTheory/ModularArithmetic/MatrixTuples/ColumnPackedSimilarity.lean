import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedFrame
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomSimilarity

/-! # Conjugation in the tuple group preserves Hom counts and support -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field belongs subst_belongs reciprocal subst_reciprocal inverse_belongs left_inverse right_inverse
   product product_congr change_belongs)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.ChainList (transform)
open PackedRectangle (mul subst_mul unit homCount homSupport)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A B G D : PTm n}

theorem packed_product (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N one A) (hb : Γ ⊢[PRAAx] belongs p N one B) :
    Γ ⊢[PRAAx] initial p N (product p N one A B) N ≐ mul p N N N (code p N A) (code p N B) := by
  have e := matrix_code hf.andE₁ hf.andE₂.andE₁ hb.andE₁
  exact (initial_congr _ _ _ (product_congr _ _ _ (.eqRefl _) e.eqSymm)).eqTrans
    (packed_product_left _ hf.andE₁ hf.andE₂.andE₁ (le_refl _) ha.andE₁)

theorem packed_code_inverse (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] belongs p N one B) :
    let M := code p N B
    let L := code p N (reciprocal p N one B)
    Γ ⊢[PRAAx] (mul p N N N L M ≐ unit p N) ⋏ (mul p N N N M L ≐ unit p N) := by
  have hp := hf.andE₁
  have hn := hf.andE₂.andE₁
  have e := matrix_code hp hn hb.andE₁
  have a : Γ ⊢[PRAAx] belongs p N one (matrix p N (code p N B)) := by
    ipra_rw [e] using [subst_belongs]
    exact hb
  have b := packed_reciprocal hf a
  ipra_rw [e] at b using [subst_mul,subst_code,subst_reciprocal]
  have l := inverse_belongs _ _ _ _ hf hb
  have x := right_inverse _ _ _ _ hp hn hb.andE₂
  have y := left_inverse _ _ _ _ hp hn hb.andE₁ hb.andE₂
  exact .andI b ((packed_product hf hb l).eqSymm.eqTrans
    ((initial_congr _ _ _ (x.eqTrans y.eqSymm)).eqTrans ((packed_product hf l hb).eqTrans b)))

theorem packed_conjugate (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] belongs p N one B) (hg : Γ ⊢[PRAAx] belongs p N one G) :
    let M := code p N B
    let L := code p N (reciprocal p N one B)
    let T := code p N G
    let S := code p N (transform p N one B G)
    Γ ⊢[PRAAx] (mul p N N N T M ≐ mul p N N N M S) ⋏ (mul p N N N S L ≐ mul p N N N L T) := by
  have a := packed_code_inverse hf hb
  have v := change_belongs _ _ _ _ _ _ hf (inverse_belongs _ _ _ _ hf hb) hb hg
  have e := (packed_product hf hg hb).eqSymm.eqTrans
    ((initial_congr _ _ _ (basis_change hf hg hb).eqSymm).eqTrans (packed_product hf hb v))
  have h := code_lt G hf.andE₁ hf.andE₂.andE₁
  exact .andI e (PackedRectangle.factor_intertwines hf.andE₁ a.andE₁ e
    ((PackedRectangle.mul_unit hf.andE₁ h).eqTrans (PackedRectangle.unit_mul hf.andE₁ h).eqSymm) a.andE₂)

theorem conjugate_counts (d C : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] belongs p N one B) (hg : Γ ⊢[PRAAx] belongs p N one G) :
    let S := code p N (transform p N one B G)
    let T := code p N G
    Γ ⊢[PRAAx] (homCount p N d S C ≐ homCount p N d T C) ⋏
      homSupport p N N d S C ≐ homSupport p N N d T C := by
  have a := packed_code_inverse hf hb
  have b := packed_conjugate hf hb hg
  exact .andI (PackedRectangle.homCount_similarity _ _ hf.andE₁
    (code_lt _ hf.andE₁ hf.andE₂.andE₁) (code_lt _ hf.andE₁ hf.andE₂.andE₁)
    a.andE₁ a.andE₂ b.andE₁ b.andE₂)
    (PackedRectangle.homSupport_similarity _ _ _ hf.andE₁ a.andE₁ a.andE₂ b.andE₁ b.andE₂)

#print axioms packed_code_inverse
#print axioms conjugate_counts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

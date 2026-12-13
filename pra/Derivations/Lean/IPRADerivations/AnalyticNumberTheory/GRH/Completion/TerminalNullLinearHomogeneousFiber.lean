import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousParts

/-! Source addresses separate a site-row pair from its component. The
delta testing an address therefore selects exactly one component. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)
open GaussianRationalHorner (qzero qmul subst_qmul qmul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_address_injective (r s m a t : PTm n) (ha : Γ ⊢[PRAAx] lt a m)
    (ht : Γ ⊢[PRAAx] lt t m) (h : Γ ⊢[PRAAx] r*m+t ≐ s*m+a) :
    Γ ⊢[PRAAx] (r ≐ s) ⋏ (a ≐ t) := by
  have pos := le_trans (Common.one_le_succ _) ha
  have l := divide_unique m (r*m+t) r t pos (congrAdd (mul_comm _ _) (.eqRefl _)) ht
  have u := divide_unique m (r*m+t) s a pos (h.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))) ha
  exact .andI (l.andE₁.eqSymm.eqTrans u.andE₁) (u.andE₂.eqSymm.eqTrans l.andE₂)

theorem source_address_delta (r s m a : PTm n) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] delta (r*m+a) (s*m+a) ≐ delta r s := by
  ipra_cases (eq_or_ne r s) as [same,diff] with [ha]
  · exact (delta_equal _ _ (congrAdd (congrMul same (.eqRefl _)) (.eqRefl _))).eqTrans
      (delta_equal _ _ same).eqSymm
  · exact (delta_unequal _ _ (.impI (diff.wk.impE
      (source_address_injective _ _ _ _ _ ha.wk ha.wk Prf.hyp0).andE₁))).eqTrans
        (delta_unequal _ _ diff).eqSymm

theorem source_address_weight (r s m a t u v : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (ht : Γ ⊢[PRAAx] lt t m) (eq : Γ ⊢[PRAAx] a ≐ t ⟶ u ≐ v) :
    Γ ⊢[PRAAx] qmul (delta (r*m+t) (s*m+a)) u ≐ qmul (delta a t) (qmul (delta r s) v) := by
  ipra_cases (eq_or_ne a t) as [same,diff] with [ha,ht,eq]
  · have cut : (a ≐ t) :: Γ ⊢[PRAAx] delta (r*m+t) (s*m+a) ≐ delta r s := by
      ipra_rw [same.eqSymm] using [subst_delta]
      exact source_address_delta _ _ _ _ ha
    refine (qmul_congr cut (eq.impE same)).eqTrans ?_
    exact ((qmul_congr (delta_equal _ _ same) (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right _ (qmul_canonical _ _)))).eqSymm
  · have ne : _ ⊢[PRAAx] neg (r*m+t ≐ s*m+a) :=
      .impI (diff.wk.impE (source_address_injective _ _ _ _ _ ha.wk ht.wk Prf.hyp0).andE₂)
    exact (qmul_congr (delta_unequal _ _ ne) (.eqRefl _)).eqTrans ((qmul_zero_left _).eqTrans
      ((qmul_congr (delta_unequal _ _ diff) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm)

#print axioms source_address_injective
#print axioms source_address_delta
#print axioms source_address_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

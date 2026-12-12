import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexForward

/-! A full-rank changed Gram action forces both determinant actions
and the original corrected action to have full rank. Use only the
rank inequality for finite matrix products. -/

set_option autoImplicit false
set_option maxHeartbeats 95000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalRankKernelComparison (rank_eq_of_same_kernel null_iff_of_row_dots rowDotsAgree)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open GaussianRationalRightMapRank (right_map_shape rank_right_map_le)
open GaussianRationalRowElimination (dotBody dotData dot_body_at subst_rowDot subst_dotData)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalRowSpanGaussianEmbedding (matrix_shape)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (same lift mul trans symm compose refl assoc get subst_same subst_lift subst_mul)
open TerminalInverseColumn (regular represented)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem agree (A B m v : PTm n) (e : Γ ⊢[PRAAx] same A B m) :
    Γ ⊢[PRAAx] rowDotsAgree A B m m v := by
  unfold rowDotsAgree
  ipra_enter [hi] with [e] using [subst_rowDot,subst_same]
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hj] with [hi,e] using [subst_dotData,subst_same]
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr (get e hi hj) (.eqRefl _)).eqTrans
    (dot_body_at _ _ _ _).eqSymm)

theorem rank_factor (Y D R m : PTm n)
    (e : Γ ⊢[PRAAx] same (lift Y m) (mul (lift D m) R m) m)
    (hy : Γ ⊢[PRAAx] regular Y m) : Γ ⊢[PRAAx] regular D m := by
  have eq : Γ ⊢[PRAAx] rank (lift Y m) m m ≐ rank (mul (lift D m) R m) m m := by
    refine rank_eq_of_same_kernel _ _ m m m (matrix_shape _ _ _) (right_map_shape _ _ _ _ _) ?_
    ipra_enter with [e] using [subst_same,subst_lift,subst_mul]
    exact null_iff_of_row_dots _ _ _ _ _ (agree _ _ _ _ e)
  have t := rank_right_map_le (lift D m) R m m m (matrix_shape D m m) (Γ := Γ)
  unfold regular at hy ⊢
  exact le_antisymm (rank_bound _ _ _) (le_congr (eq.eqSymm.eqTrans hy) (.eqRefl _) t)

private theorem of_factor (F Y D R m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (e : Γ ⊢[PRAAx] same (action F Y m) (mul (action F D m) R m) m)
    (full : Γ ⊢[PRAAx] regular (multiplicationMatrix F Y m) m) :
    Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m := by
  have y : Γ ⊢[PRAAx] same (lift (multiplicationMatrix F Y m) m) (action F Y m) m :=
    represented F Y m hm hf hy
  have d : Γ ⊢[PRAAx] same (lift (multiplicationMatrix F D m) m) (action F D m) m :=
    represented F D m hm hf hd
  have q := TerminalIndexedMatrix.trans y e
  have d' := TerminalIndexedMatrix.symm d
  have rhs := compose d' (refl R m)
  have z := TerminalIndexedMatrix.trans q rhs
  exact rank_factor (multiplicationMatrix F Y m) (multiplicationMatrix F D m) R m z full

private theorem flip (F D E X Y m : PTm n) (f : Γ ⊢[PRAAx] forward F D E X Y m) :
    Γ ⊢[PRAAx] forward F E D X Y m := by
  have a := assoc (Γ := Γ) (action F E m) (action F D m) (action F X m) m
  have b := compose (commute (Γ := Γ) F E D m) (refl (action F X m) m)
  have c := assoc (Γ := Γ) (action F D m) (action F E m) (action F X m) m
  unfold forward at f ⊢
  have t := TerminalIndexedMatrix.trans f (TerminalIndexedMatrix.symm a)
  have h := TerminalIndexedMatrix.trans t b
  exact TerminalIndexedMatrix.trans h c

theorem all_regular (F D E X Y m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hd : Γ ⊢[PRAAx] rowShape D m zero) (he : Γ ⊢[PRAAx] rowShape E m zero)
    (hx : Γ ⊢[PRAAx] rowShape X m zero) (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (f : Γ ⊢[PRAAx] forward F D E X Y m)
    (full : Γ ⊢[PRAAx] regular (multiplicationMatrix F Y m) m) :
    Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m ⋏ regular (multiplicationMatrix F E m) m ⋏
      regular (multiplicationMatrix F X m) m := by
  have j := flip F D E X Y m f
  unfold forward at j f
  have d := of_factor F Y D (mul (action F E m) (action F X m) m) m hm hf hy hd j full
  have e := of_factor F Y E (mul (action F D m) (action F X m) m) m hm hf hy he f full
  have t : Γ ⊢[PRAAx] forward F X E D Y m := by
    unfold forward
    have u := compose (refl (action F E m) m) (commute (Γ := Γ) F D X m)
    have v := TerminalIndexedMatrix.trans f u
    exact v
  have i := flip F X E D Y m t
  unfold forward at i
  have x := of_factor F Y X (mul (action F E m) (action F D m) m) m hm hf hy hx i full
  exact .andI d (.andI e x)

#print axioms rank_factor
#print axioms all_regular

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

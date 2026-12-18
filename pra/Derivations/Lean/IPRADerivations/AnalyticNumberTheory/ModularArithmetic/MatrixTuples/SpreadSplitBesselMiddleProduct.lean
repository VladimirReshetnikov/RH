import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselMiddlePattern

/-! # The middle projection is multiplicative on retained tuples

The mask is closed under inversion, so the projected tuple is
invertible. Two retained tuples agree in the middle precisely when
their relative position is pure. -/

set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding identity subst_identity
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (field reciprocal product code_product code_relative code_identity
  slice_product slice_valid belongs_of_valid right_identity reciprocal_lt subst_slice subst_upperAt
  subst_product slice_lt identity_lt product_congr cancel_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g h : PTm n}

def accepted (q r k f g : PTm n) :=
  lt g (Tuple.total q (dimension r k) f) ⋏ neg (inst2 keep g (params q r k f) ≐ zero)

ipra_subst accepted [Tuple.subst_total,subst_dimension,subst_inst2,subst_params]

theorem accepted_move (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (a : Γ ⊢[PRAAx] accepted q r k f g) (b : Γ ⊢[PRAAx] accepted q r k f h) :
    Γ ⊢[PRAAx] accepted q r k f (Tuple.move rev q (dimension r k) f g h) := by
  refine .andI (Tuple.move_lt rev hq a.andE₁ b.andE₁) ?_
  cases rev
  · exact keep_mul hq a.andE₁ b.andE₁ a.andE₂ b.andE₂
  exact keep_relative hq a.andE₁ b.andE₁ a.andE₂ b.andE₂

theorem accepted_of_pure (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (h : Γ ⊢[PRAAx] pure q r k f g) : Γ ⊢[PRAAx] accepted q r k f g :=
  .andI hg (keep_of_pure hq h)

theorem code_inverse (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f)) :
    let d := dimension r k
    Γ ⊢[PRAAx] Tuple.code q d f (Tuple.move true q d f g zero) ≐
      reciprocal q d f (Tuple.code q d f g) := by
  intro d
  have hq := e.andE₁
  have hd := e.andE₂.andE₁
  have origin := Tuple.total_pos d f hq
  refine (Tuple.code_move true hq hg origin).eqTrans ((code_relative e (Tuple.code_valid hg)
    (Tuple.code_valid origin)).eqTrans ?_)
  exact (product_congr _ _ _ (.eqRefl _) ((Tuple.code_zero d f hq).eqTrans
    (code_identity f hq hd))).eqTrans (right_identity _ _ _ _ hq hd (reciprocal_lt _ _ _ _ hq hd))

theorem middle_valid (e : Γ ⊢[PRAAx] field q (dimension r k)) (hk : Γ ⊢[PRAAx] le one k)
    (a : Γ ⊢[PRAAx] accepted q r k f g) :
    Γ ⊢[PRAAx] Tuple.valid q k f (middle q r k f g) := by
  refine slice_valid e.andE₁ hk (middle_fits _ _) (Tuple.code_valid a.andE₁)
    (kept_upper e.andE₁ a.andE₂) ?_
  have b := kept_upper e.andE₁ (keep_inverse e.andE₁ a.andE₁ a.andE₂)
  ipra_rw [code_inverse e a.andE₁] at b using [subst_upperAt]
  exact b

theorem middle_mul (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le one k)
    (a : Γ ⊢[PRAAx] accepted q r k f g) (b : Γ ⊢[PRAAx] accepted q r k f h) :
    Γ ⊢[PRAAx] middle q r k f (Tuple.move false q (dimension r k) f g h) ≐
      product q k f (middle q r k f g) (middle q r k f h) := by
  have hd : Γ ⊢[PRAAx] le one (dimension r k) := by ipra_le! using [dimension]
  have z := (Tuple.code_move false hq a.andE₁ b.andE₁).eqTrans
    (code_product hq hd (Tuple.code_valid a.andE₁) (Tuple.code_valid b.andE₁))
  unfold middle
  ipra_rw [z] using [subst_slice]
  exact slice_product hq hk (middle_fits _ _) (kept_upper hq a.andE₂) (kept_upper hq b.andE₂)

theorem middle_mul_pure (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le one k)
    (a : Γ ⊢[PRAAx] accepted q r k f g)
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (b : Γ ⊢[PRAAx] pure q r k f h) :
    Γ ⊢[PRAAx] middle q r k f (Tuple.move false q (dimension r k) f g h) ≐ middle q r k f g :=
  (middle_mul hq hk a (accepted_of_pure hq hh b)).eqTrans ((product_congr _ _ _ (.eqRefl _)
    (middle_of_pure hq hk b)).eqTrans (right_identity _ _ _ _ hq hk (slice_lt _ _ _ _ hq hk)))

theorem relative_pure (e : Γ ⊢[PRAAx] field q (dimension r k)) (hk : Γ ⊢[PRAAx] le one k)
    (a : Γ ⊢[PRAAx] accepted q r k f g) (b : Γ ⊢[PRAAx] accepted q r k f h)
    (eq : Γ ⊢[PRAAx] middle q r k f g ≐ middle q r k f h) :
    Γ ⊢[PRAAx] pure q r k f (Tuple.move true q (dimension r k) f g h) := by
  have hq := e.andE₁
  have t := accepted_move true hq a b
  have inv := belongs_of_valid hq (middle_valid e hk a)
  have prod := middle_mul hq hk a t
  have back : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f g
      (Tuple.move true q (dimension r k) f g h) ≐ h := Tuple.undo_move true hq a.andE₁ b.andE₁
  ipra_rw [back] at prod using [subst_middle]
  refine pure_of_middle hq t.andE₂ (cancel_left _ _ _ _ _ _ hq hk inv.andE₂
    (slice_lt _ _ _ _ hq hk) (identity_lt _ _ _ hq hk) ?_)
  exact prod.eqSymm.eqTrans (eq.eqSymm.eqTrans (right_identity _ _ _ _ hq hk inv.andE₁).eqSymm)

#print axioms middle_valid
#print axioms middle_mul
#print axioms relative_pure

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

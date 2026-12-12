import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterExponentTransport

/-! A bounded reflection of the exponent laws on the guarded subgroup table. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterExponentCheck

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula formula_subst bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RawExponentTableProgram (totientT subst_totientT)
open RetainedCharacterSubgroupReturn (member subst_member)
open RetainedCharacterSubgroupLift (exponentLaw subst_exponentLaw exponent_at_product)
open RetainedCharacterSubgroupScan (tableBody table_member_range)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exponents at members lie in the literal original character order. -/
def exponentBound (q H W : PTm n) : Fm PTm n :=
  .all (member tableBody (Syn.shift H) (var 0) ⟶
    lt (inst2 tableBody (var 0) (Syn.shift W)) (totientT (Syn.shift q)))

ipra_subst exponentBound [subst_member,subst_inst2,subst_totientT,Syn.subst_shift,Syn.shift_subst]

/-- Identity, range and multiplication for the stored exponent table. -/
def invariant (q H W : PTm n) : Fm PTm n :=
  (inst2 tableBody (rem one q) W ≐ zero) ⋏ exponentBound q H W ⋏ exponentLaw tableBody tableBody q H W

ipra_subst invariant [subst_inst2,subst_exponentBound,subst_exponentLaw,rem]

theorem exponent_bound_at (q H W a : PTm n) (h : Γ ⊢[PRAAx] exponentBound q H W)
    (ha : Γ ⊢[PRAAx] member tableBody H a) :
    Γ ⊢[PRAAx] lt (inst2 tableBody a W) (totientT q) := by
  ipra_elim h at a with [ha] using [exponentBound]

private def memberTest (H a : PTm n) : BFm n := .eq (inst2 tableBody a H) one

private def rangeTest (q H W : PTm n) : BFm n :=
  .all q (.imp (memberTest (Syn.shift H) (var 0))
    (.lt (inst2 tableBody (var 0) (Syn.shift W)) (totientT (Syn.shift q))))

private def productWith (q H W a : PTm n) : BFm n :=
  .all q (.imp (.and (memberTest (Syn.shift H) (Syn.shift a)) (memberTest (Syn.shift H) (var 0)))
    (.eq (inst2 tableBody (rem (Syn.shift a*var 0) (Syn.shift q)) (Syn.shift W))
      (rem (inst2 tableBody (Syn.shift a) (Syn.shift W)+inst2 tableBody (var 0) (Syn.shift W))
        (totientT (Syn.shift q)))))

private def productTest (q H W : PTm n) : BFm n :=
  .all q (productWith (Syn.shift q) (Syn.shift H) (Syn.shift W) (var 0))

private def specification (q H W : PTm n) : BFm n :=
  .and (.eq (inst2 tableBody (rem one q) W) zero) (.and (rangeTest q H W) (productTest q H W))

private theorem subst_memberTest {m : ℕ} (σ : Fin n → PTm m) (H a : PTm n) :
    (memberTest H a).subst σ = memberTest (Syn.subst σ H) (Syn.subst σ a) := by
  simp only [memberTest,BFm.subst,subst_inst2,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem subst_rangeTest {m : ℕ} (σ : Fin n → PTm m) (q H W : PTm n) :
    (rangeTest q H W).subst σ = rangeTest (Syn.subst σ q) (Syn.subst σ H) (Syn.subst σ W) := by
  simp only [rangeTest,BFm.subst,BFm.lt,BFm.le,subst_memberTest,subst_inst2,subst_totientT,
    PTm.subst_monus,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,Syn.subst_var,Syn.up_zero,subst_up_shift']

private theorem subst_productWith {m : ℕ} (σ : Fin n → PTm m) (q H W a : PTm n) :
    (productWith q H W a).subst σ =
      productWith (Syn.subst σ q) (Syn.subst σ H) (Syn.subst σ W) (Syn.subst σ a) := by
  simp only [productWith,BFm.subst,subst_memberTest,subst_inst2,subst_totientT,
    rem,subst_ap2,PTm.subst_mul,PTm.subst_add,Syn.subst_var,Syn.up_zero,subst_up_shift']

private theorem subst_productTest {m : ℕ} (σ : Fin n → PTm m) (q H W : PTm n) :
    (productTest q H W).subst σ = productTest (Syn.subst σ q) (Syn.subst σ H) (Syn.subst σ W) := by
  simp only [productTest,BFm.subst,subst_productWith,Syn.subst_var,Syn.up_zero,subst_up_shift']

private theorem subst_specification {m : ℕ} (σ : Fin n → PTm m) (q H W : PTm n) :
    (specification q H W).subst σ =
      specification (Syn.subst σ q) (Syn.subst σ H) (Syn.subst σ W) := by
  simp only [specification,BFm.subst,subst_inst2,subst_rangeTest,subst_productTest,
    rem,subst_ap2,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

/-- Literal bounded test for the exponent table over the supplied subgroup. -/
def expCheck (q H W : PTm n) : PTm n := bit (specification (var 0 : PTm 3) (var 1) (var 2)) ![q,H,W]

theorem subst_expCheck {m : ℕ} (σ : Fin n → PTm m) (q H W : PTm n) :
    Syn.subst σ (expCheck q H W) = expCheck (Syn.subst σ q) (Syn.subst σ H) (Syn.subst σ W) := by
  simp only [expCheck,bit_subst,subst_vecCons,subst_vecEmpty]

private theorem checking (q H W : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (expCheck q H W ≐ one) (formula (specification q H W)) := by
  have source := bounded_reflection (Γ := Γ) (specification (var 0 : PTm 3) (var 1) (var 2)) ![q,H,W]
  rw [← formula_subst,subst_specification] at source
  simpa only [expCheck,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using source

private theorem range_at (q H W a : PTm n) (h : Γ ⊢[PRAAx] formula (rangeTest q H W))
    (har : Γ ⊢[PRAAx] lt a q) (ha : Γ ⊢[PRAAx] member tableBody H a) :
    Γ ⊢[PRAAx] lt (inst2 tableBody a W) (totientT q) := by
  ipra_elim h at a with [har, ha] using [rangeTest, formula, BFm.lt, BFm.le, memberTest, member, lt, le]

private theorem product_at (q H W a b : PTm n) (h : Γ ⊢[PRAAx] formula (productTest q H W))
    (har : Γ ⊢[PRAAx] lt a q) (hbr : Γ ⊢[PRAAx] lt b q)
    (ha : Γ ⊢[PRAAx] member tableBody H a) (hb : Γ ⊢[PRAAx] member tableBody H b) :
    Γ ⊢[PRAAx] inst2 tableBody (rem (a*b) q) W ≐
      rem (inst2 tableBody a W+inst2 tableBody b W) (totientT q) := by
  have passed : Γ ⊢[PRAAx] formula (productWith q H W a) := by
    ipra_elim h at a with [har] using [productTest, formula, ← formula_subst, subst_productWith]
  ipra_elim passed at b with [hbr, .andI ha hb] using [productWith, formula, memberTest, member, rem]

theorem invariant_of_exp_check (q H W : PTm n) (width : Γ ⊢[PRAAx] length H ≐ q)
    (h : Γ ⊢[PRAAx] expCheck q H W ≐ one) : Γ ⊢[PRAAx] invariant q H W := by
  have valid := (checking q H W).iffMp h
  have bound : Γ ⊢[PRAAx] exponentBound q H W := by
    unfold exponentBound
    ipra_enter [ha] with [hR := valid.andE₂.andE₁, hw := width] using
      [← formula_subst, subst_rangeTest, length, subst_fstT]
    exact range_at _ _ _ (var 0) hR (lt_congr (.eqRefl _) hw (table_member_range _ _ ha)) ha
  have law : Γ ⊢[PRAAx] exponentLaw tableBody tableBody q H W := by
    unfold exponentLaw
    ipra_enter [pair] with [hP := valid.andE₂.andE₂, hw := width] using
      [← formula_subst, subst_productTest, length, subst_fstT]
    exact product_at _ _ _ (var 1) (var 0) hP
      (lt_congr (.eqRefl _) hw (table_member_range _ _ pair.andE₁))
      (lt_congr (.eqRefl _) hw (table_member_range _ _ pair.andE₂)) pair.andE₁ pair.andE₂
  exact .andI valid.andE₁ (.andI bound law)

theorem exp_check_of_invariant (q H W : PTm n) (h : Γ ⊢[PRAAx] invariant q H W) :
    Γ ⊢[PRAAx] expCheck q H W ≐ one := by
  have range : Γ ⊢[PRAAx] formula (rangeTest q H W) := by
    dsimp only [rangeTest, formula, memberTest]
    ipra_enter [hlt, ha] with [hs := h] using [subst_invariant, member, BFm.lt, BFm.le, lt, le]
    exact exponent_bound_at _ _ _ (var 0) hs.andE₂.andE₁ ha
  have product : Γ ⊢[PRAAx] formula (productTest q H W) := by
    dsimp only [productTest, formula]
    ipra_enter [hlt1] with [h1 := h] using [subst_invariant, subst_productWith]
    dsimp only [productWith, formula, memberTest]
    ipra_enter [hlt2, pair] with [hs := h1] using [subst_invariant, member, Syn.subst_var]
    exact exponent_at_product tableBody tableBody _ _ _ _ (var 0) hs.andE₂.andE₂ pair.andE₁ pair.andE₂
  exact (checking q H W).iffMpr (.andI h.andE₁ (.andI range product))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterExponentCheck

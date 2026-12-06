import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterSubgroupScan

/-! The fixed-width table's subgroup laws become a quantifier-free
test through bounded reflection. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupCheck

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RetainedCharacterSubgroupReturn (member productClosed quotientClosed product_at quotient_at)
open RetainedCharacterEnlargedSubgroup (unitSupported unit_supported_at)
open RetainedCharacterEnlargementClosure (subgroup subst_subgroup)
open RetainedCharacterSubgroupScan (tableBody table_member_range)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def memberTest (T a : PTm n) : BFm n := .eq (inst2 tableBody a T) one

private def productWith (q T a : PTm n) : BFm n :=
  .all q (.imp (.and (memberTest (Syn.shift T) (Syn.shift a)) (memberTest (Syn.shift T) (var 0)))
    (memberTest (Syn.shift T) (rem (Syn.shift a * var 0) (Syn.shift q))))

private def quotientWith (q T a : PTm n) : BFm n :=
  .all q (.imp (.and (memberTest (Syn.shift T) (Syn.shift a))
    (memberTest (Syn.shift T) (rem (Syn.shift a * var 0) (Syn.shift q))))
      (memberTest (Syn.shift T) (var 0)))

private def units (q T : PTm n) : BFm n :=
  .all q (.imp (memberTest (Syn.shift T) (var 0)) (.eq (gcd (var 0) (Syn.shift q)) one))

private def products (q T : PTm n) : BFm n :=
  .all q (productWith (Syn.shift q) (Syn.shift T) (var 0))

private def quotients (q T : PTm n) : BFm n :=
  .all q (quotientWith (Syn.shift q) (Syn.shift T) (var 0))

private theorem subst_memberTest {m : ℕ} (σ : Fin n → PTm m) (T a : PTm n) :
    (memberTest T a).subst σ = memberTest (Syn.subst σ T) (Syn.subst σ a) := by
  simp only [memberTest,BFm.subst,subst_inst2,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem subst_productWith {m : ℕ} (σ : Fin n → PTm m) (q T a : PTm n) :
    (productWith q T a).subst σ = productWith (Syn.subst σ q) (Syn.subst σ T) (Syn.subst σ a) := by
  simp only [productWith,BFm.subst,subst_memberTest,rem,subst_ap2,PTm.subst_mul,
    Syn.subst_var,Syn.up_zero,LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift']

private theorem subst_quotientWith {m : ℕ} (σ : Fin n → PTm m) (q T a : PTm n) :
    (quotientWith q T a).subst σ = quotientWith (Syn.subst σ q) (Syn.subst σ T) (Syn.subst σ a) := by
  simp only [quotientWith,BFm.subst,subst_memberTest,rem,subst_ap2,PTm.subst_mul,
    Syn.subst_var,Syn.up_zero,LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift']

private theorem subst_units {m : ℕ} (σ : Fin n → PTm m) (q T : PTm n) :
    (units q T).subst σ = units (Syn.subst σ q) (Syn.subst σ T) := by
  simp only [units,BFm.subst,subst_memberTest,subst_gcd',Syn.subst_var,Syn.up_zero,
    LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift',ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem subst_products {m : ℕ} (σ : Fin n → PTm m) (q T : PTm n) :
    (products q T).subst σ = products (Syn.subst σ q) (Syn.subst σ T) := by
  simp only [products,BFm.subst,subst_productWith,Syn.subst_var,Syn.up_zero,LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift']

private theorem subst_quotients {m : ℕ} (σ : Fin n → PTm m) (q T : PTm n) :
    (quotients q T).subst σ = quotients (Syn.subst σ q) (Syn.subst σ T) := by
  simp only [quotients,BFm.subst,subst_quotientWith,Syn.subst_var,Syn.up_zero,LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift']

private def specification (q T : PTm n) : BFm n :=
  .and (.eq (length T) q)
    (.and (memberTest T (rem one q)) (.and (units q T) (.and (products q T) (quotients q T))))

private theorem subst_specification {m : ℕ} (σ : Fin n → PTm m) (q T : PTm n) :
    (specification q T).subst σ = specification (Syn.subst σ q) (Syn.subst σ T) := by
  simp only [specification,BFm.subst,subst_memberTest,subst_units,subst_products,subst_quotients,
    rem,subst_ap2,length,subst_fstT,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

/-- Test the literal table with its expected width and all group laws. -/
def check (q T : PTm n) : PTm n := bit (specification (var 0 : PTm 2) (var 1)) ![q,T]

theorem subst_check {m : ℕ} (σ : Fin n → PTm m) (q T : PTm n) :
    Syn.subst σ (check q T) = check (Syn.subst σ q) (Syn.subst σ T) := by
  simp only [check,bit_subst,subst_vecCons,subst_vecEmpty]

private theorem checking (q T : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (check q T ≐ one) (formula (specification q T)) := by
  have source := bounded_reflection (Γ := Γ) (specification (var 0 : PTm 2) (var 1)) ![q,T]
  rw [← LeanProofs.IPRA.Foundations.BoundedSyntax.formula_subst,subst_specification] at source
  simpa only [check,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using source

private theorem units_at (q T a : PTm n) (h : Γ ⊢[PRAAx] formula (units q T))
    (har : Γ ⊢[PRAAx] lt a q) (ha : Γ ⊢[PRAAx] member tableBody T a) :
    Γ ⊢[PRAAx] gcd a q ≐ one := by
  have next : Γ ⊢[PRAAx] lt a q ⟶ (member tableBody T a ⟶ (gcd a q ≐ one)) := by
    ipra_simpa_inst [units,formula,memberTest,member,Fm.subst_imp,Fm.subst_eq,subst_inst2,
      subst_lt,subst_gcd',ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using h.allE a
  exact .impE (.impE next har) ha

private theorem products_at (q T a b : PTm n) (h : Γ ⊢[PRAAx] formula (products q T))
    (har : Γ ⊢[PRAAx] lt a q) (hbr : Γ ⊢[PRAAx] lt b q)
    (ha : Γ ⊢[PRAAx] member tableBody T a) (hb : Γ ⊢[PRAAx] member tableBody T b) :
    Γ ⊢[PRAAx] member tableBody T (rem (a*b) q) := by
  have passed : Γ ⊢[PRAAx] formula (productWith q T a) := by
    ipra_elim h at a with [har] using [products, formula,
      ← LeanProofs.IPRA.Foundations.BoundedSyntax.formula_subst, subst_productWith]
  ipra_elim passed at b with [hbr, .andI ha hb] using [productWith, formula, memberTest, member]

private theorem quotients_at (q T a b : PTm n) (h : Γ ⊢[PRAAx] formula (quotients q T))
    (har : Γ ⊢[PRAAx] lt a q) (hbr : Γ ⊢[PRAAx] lt b q)
    (ha : Γ ⊢[PRAAx] member tableBody T a) (hb : Γ ⊢[PRAAx] member tableBody T (rem (a*b) q)) :
    Γ ⊢[PRAAx] member tableBody T b := by
  have passed : Γ ⊢[PRAAx] formula (quotientWith q T a) := by
    ipra_elim h at a with [har] using [quotients, formula,
      ← LeanProofs.IPRA.Foundations.BoundedSyntax.formula_subst, subst_quotientWith]
  ipra_elim passed at b with [hbr, .andI ha hb] using [quotientWith, formula, memberTest, member]

private theorem product_closed (q T : PTm n) (w : Γ ⊢[PRAAx] length T ≐ q)
    (h : Γ ⊢[PRAAx] formula (products q T)) : Γ ⊢[PRAAx] productClosed tableBody q T := by
  unfold productClosed
  ipra_enter [H] with [w, h] using [← LeanProofs.IPRA.Foundations.BoundedSyntax.formula_subst, subst_products]
  exact products_at _ _ _ _ h
    (lt_congr (.eqRefl _) w (table_member_range _ _ H.andE₁))
    (lt_congr (.eqRefl _) w (table_member_range _ _ H.andE₂)) H.andE₁ H.andE₂

private theorem quotient_closed (q T : PTm n) (w : Γ ⊢[PRAAx] length T ≐ q)
    (h : Γ ⊢[PRAAx] formula (quotients q T)) : Γ ⊢[PRAAx] quotientClosed tableBody q T := by
  unfold quotientClosed
  ipra_enter [H] with [w, h] using [← LeanProofs.IPRA.Foundations.BoundedSyntax.formula_subst, subst_quotients]
  exact quotients_at _ _ _ _ h
    (lt_congr (.eqRefl _) w (table_member_range _ _ H.andE₂.andE₁)) H.andE₁ H.andE₂.andE₁ H.andE₂.andE₂

theorem subgroup_of_check (q T : PTm n) (h : Γ ⊢[PRAAx] check q T ≐ one) :
    Γ ⊢[PRAAx] (length T ≐ q) ⋏ subgroup tableBody q T := by
  have valid := (checking q T).iffMp h
  have w : Γ ⊢[PRAAx] length T ≐ q := valid.andE₁
  have hs : Γ ⊢[PRAAx] unitSupported tableBody q T := by
    unfold unitSupported
    ipra_enter [ha] with [w, hu := valid.andE₂.andE₂.andE₁]
      using [← LeanProofs.IPRA.Foundations.BoundedSyntax.formula_subst, subst_units]
    have range := lt_congr (.eqRefl (var 0)) w (table_member_range _ (var 0) ha)
    exact .andI range (units_at _ _ (var 0) hu range ha)
  exact .andI w (.andI valid.andE₂.andE₁ (.andI hs (.andI
    (product_closed q T w valid.andE₂.andE₂.andE₂.andE₁)
    (quotient_closed q T w valid.andE₂.andE₂.andE₂.andE₂))))

theorem check_of_subgroup (q T : PTm n) (w : Γ ⊢[PRAAx] length T ≐ q)
    (h : Γ ⊢[PRAAx] subgroup tableBody q T) : Γ ⊢[PRAAx] check q T ≐ one := by
  have hs : Γ ⊢[PRAAx] formula (units q T) := by
    unfold units formula memberTest
    ipra_enter [_har, ha] with [h]
    exact (unit_supported_at tableBody _ _ (var 0) h.andE₂.andE₁ ha).andE₂
  have hp : Γ ⊢[PRAAx] formula (products q T) := by
    unfold products productWith formula memberTest
    ipra_enter [_har, _hbr, H] with [h]
    exact product_at tableBody _ _ _ _ h.andE₂.andE₂.andE₁ H.andE₁ H.andE₂
  have hc : Γ ⊢[PRAAx] formula (quotients q T) := by
    unfold quotients quotientWith formula memberTest
    ipra_enter [_har, hbr, H] with [h]
    exact quotient_at tableBody _ _ _ _ h.andE₂.andE₂.andE₂ hbr H.andE₁ H.andE₂
  exact (checking q T).iffMpr (.andI w (.andI h.andE₁ (.andI hs (.andI hp hc))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupCheck

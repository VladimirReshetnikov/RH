import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonReadback

/-! With one entry per embedding, conjugates of equal valuation
can incur different local charges. For the aggregate norm only
the constant coefficient of each partial product is needed.
Thus we may omit the ordering and take any common positive
denominator for this calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 635000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingUnits

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open Products (fact)
open RationalPrimeValuation (value)
open TerminalEmbeddingMean (total packet rows)
open TerminalGainFold (weighted)
open TerminalNewtonFactors (Table)
open TerminalNewtonPrefix (subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constants (R : Table) (V : ZB) (m y : PTm n) :=
  R.unit zero y ⋏ Fm.all (lt (var 0) (Syn.shift m) ⟶ R.constant V (var 0) (Syn.shift y))

def product (R : Table) (V : ZB) (i y : PTm n) :=
  R.present i zero y ⋏ ZT.eq (R.val i zero y) (V.sum i y)

def norm (R : Table) (q F m p y : PTm n) :=
  R.present m zero y ⟶ ZT.eq (R.val m zero y) (ZT.ofNat F*value p q)

ipra_subst constants [Syn.subst_shift,Syn.shift_subst,Table.subst_unit,Table.subst_constant]
ipra_subst product [Table.subst_present,Table.subst_val,subst_sum,ZT.subst_eq]

theorem accumulate (R : Table) (V : ZB) (m y : PTm n)
    (d : Γ ⊢[PRAAx] constants R V m y) :
    Γ ⊢[PRAAx] product R V m y := by
  ipra_induct_upto m (by exact ⟨trivial,trivial⟩) using [subst_product]
  · refine .andI d.andE₁.andE₁ (ZT.derive ?_)
    simp only [ZT.toZ_eq d.andE₁.andE₂,ZT.toZ_ofNat,Q.mk_zero,map_zero,ZB.toZ_sum_zero]
  · ipra_step [ih,hi] with [d] using [subst_constants,subst_product]
    ipra_specialize d.andE₂ at (var 0) as a with [hi,ih.andE₁] using [Table.constant,Table.subst_val,Table.subst_present,TerminalNewtonPrefix.subst_val,ZT.subst_eq]
    refine .andI a.andE₁ (ZT.derive ?_)
    simp only [ZT.toZ_eq a.andE₂,ZT.toZ_add,ZT.toZ_eq ih.andE₂,ZB.toZ_sum_succ]

theorem units (V : ZB) (m y : PTm n) :
    ZT.toZ Γ (total V one m y) = ZT.toZ Γ (V.sum m y) := by
  apply ZB.toZ_sum_congr
  ipra_enter [_hi]
  apply ZT.derive
  simp only [weighted,ZB.toZ_val,inst2_mul]
  have h (i z : PTm (n+1)) : inst2 one i z = one := by
    simp only [inst2,one,PTm.subst_succ,PTm.subst_zero]
  simp only [h,Q.mk_mul,Q.mk_one,mul_one]

theorem expanded (R : Table) (V E : ZB) (q F m p y : PTm n) (g : ZT n)
    (d : Γ ⊢[PRAAx] constants R V m y)
    (h : Γ ⊢[PRAAx] norm R q F m p y)
    (localPrices : Γ ⊢[PRAAx] rows V E one m y (ZT.ofNat F*g)) :
    Γ ⊢[PRAAx] packet V E one q F m p y g := by
  have a := accumulate R V m y d
  refine .andI (sum_one_body _ _) (.andI (ZT.derive ?_) localPrices)
  exact (units _ _ _).trans ((ZT.toZ_eq a.andE₂).symm.trans (ZT.toZ_eq (h.impE a.andE₁)))

theorem of_table (R : Table) (V E : ZB) (P L m p y : PTm n) (g : ZT n)
    (d : Γ ⊢[PRAAx] R.data V m y)
    (h : Γ ⊢[PRAAx] R.aligned P p L m y)
    (localPrices : Γ ⊢[PRAAx] rows V E one m y (ZT.ofNat (fact L)*g)) :
    Γ ⊢[PRAAx] packet V E one (entry P zero) (fact L) m p y g := by
  apply expanded R _ _ _ _ _ _ _ _ _ _ localPrices
  · refine .andI d.andE₂.andE₁ ?_
    ipra_enter [hi]
    exact (d.andE₂.andE₂.allOpen.wk.impE hi).andE₂.andE₁
  · have r := R.aligned_at P p L m y zero h (zero_le _)
    exact .impI (r.andE₂.wk.impE Prf.hyp0).andE₂

#print axioms expanded
#print axioms of_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingUnits

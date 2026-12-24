import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicDivisionProduct
import IPRADerivations.Foundations.GeneratedModels.FirstPreimage

/-! # Recovering a division step from a multiplication table

A row is divisible when it lies in the image of multiplication.
Only in-range outputs need unique preimages. All products outside
the table may share one overflow value. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.Division

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstPreimage (inverse inverse_lt_iff inverse_exact)

def multiple (M : PRAModel) (x : M.V) (F : PTm 3) (E t k : PTm 1) : Prop :=
  ∃ l, lt l E ∈ theory M x ∧ (inst3 F t l (var 0) ≐ k) ∈ theory M x

structure productStep (M : PRAModel) (x : M.V) (E K r X t q z : PTm 1)
    (u p : PTm 2) (A F : PTm 3) : Prop where
  cancel : ∀ a b, lt a E ∈ theory M x → lt b E ∈ theory M x →
    lt (inst3 F t a (var 0)) E ∈ theory M x →
    (inst3 F t a (var 0) ≐ inst3 F t b (var 0)) ∈ theory M x → (a ≐ b) ∈ theory M x
  occupied : ∀ l, lt l E ∈ theory M x → lt (inst3 F t l (var 0)) E ∈ theory M x →
    lt l K ∈ theory M x ∧ lt (inst3 F t l (var 0)) K ∈ theory M x
  size : ∀ l, lt l E ∈ theory M x → lt (inst3 F t l (var 0)) E ∈ theory M x →
    (inst2 u (inst3 F t l (var 0)) (var 0) ≐ q * inst2 u l (var 0)) ∈ theory M x
  cut : ∀ l, lt l E ∈ theory M x → lt (inst3 F t l (var 0)) E ∉ theory M x →
    le X (q * inst2 u l (var 0)) ∈ theory M x
  earlier : ∀ l i, lt l E ∈ theory M x → lt i t ∈ theory M x →
    lt (inst3 F t l (var 0)) E ∈ theory M x →
    (multiple M x F E i (inst3 F t l (var 0)) ↔ multiple M x F E i l)
  action : ∀ l j, lt l E ∈ theory M x → lt j r ∈ theory M x →
    lt (inst3 F t l (var 0)) E ∈ theory M x →
    (inst3 A (inst3 F t l (var 0)) j (var 0) ≐ inst2 p (inst3 A l j (var 0)) z) ∈ theory M x

variable {M : PRAModel} {x : M.V} {E K r X t q z k : PTm 1} {u p : PTm 2} {A F : PTm 3}

theorem productStep.division (h : productStep M x E K r X t q z u p A F) :
    multiplication M x E K r X t q z u (quotient F t) p A (inverse F E) := by
  constructor <;> simp only [quotient_at]
  · intro l k hl hk
    apply inverse_exact F hl
    intro a b ha hb ea eb
    exact h.cancel a b ha hb (ipra_fact [ea,hk] => lt_congr ea.eqSymm (.eqRefl _) hk)
      (ipra_fact [ea,eb] => ea.eqTrans eb.eqSymm)
  · exact h.occupied
  · exact h.size
  · exact h.cut
  · intro l i hl hi hit
    rw [inverse_lt_iff,inverse_lt_iff]
    exact h.earlier l i hl hi hit
  · exact h.action

theorem productStep.no_unit (h : productStep M x E K r X t q z u p A F)
    (hk : lt k E ∈ theory M x) (unit : (inst2 u k (var 0) ≐ one) ∈ theory M x)
    (hq : lt one q ∈ theory M x)
    (pos : ∀ l, lt l E ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x) :
    ¬ multiple M x F E t k := by
  rintro ⟨l,hl,hit⟩
  have bound := ipra_fact [hit,hk] => lt_congr hit.eqSymm (.eqRefl _) hk
  have small : le q one ∈ theory M x := by
    ipra_derive [size := h.size l hl bound,hit,unit,positive := pos l hl]
    exact le_congr (Common.mul_one_right q)
      (size.eqSymm.eqTrans ((congrInst2 u hit (.eqRefl _)).eqTrans unit))
      (mul_le_mul_left q positive)
  exact (show Fm.bot ∈ theory M x from ipra_fact [small,hq] => le_lt_absurd _ small hq)

#print axioms productStep.division
#print axioms productStep.no_unit

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.Division

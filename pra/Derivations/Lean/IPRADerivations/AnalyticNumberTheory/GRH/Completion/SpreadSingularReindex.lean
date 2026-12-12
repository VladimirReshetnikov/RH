import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSingularChange

/-! Transport multiplication on the two sides through the
rank and selection maps of the actual survivor interval. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transportIndex (p N s a b i : PTm n) :=
  index p N s (twoSided p N s a b (survivor p N s i))

ipra_subst transportIndex

theorem index_congr (p N s : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] index p N s a ≐ index p N s b := by
  ipra_rw [h] using [subst_index]

theorem survivor_belongs (p N s i : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    Γ ⊢[PRAAx] belongs p N s (survivor p N s i) := by
  have h := enumerate _ _ _ _ f.andE₁ f.andE₂.andE₂ hi
  exact .andI h.andE₁ h.andE₂.andE₁

theorem transport_read (p N s a b i : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    let j := transportIndex p N s a b i
    Γ ⊢[PRAAx] lt j (survivors p N s) ⋏
      survivor p N s j ≐ twoSided p N s a b (survivor p N s i) := by
  have h := change_belongs _ _ _ _ _ _ f ha hb (survivor_belongs _ _ _ _ f hi)
  exact locate_tuple _ _ _ _ f.andE₁ h.andE₁ h.andE₂

theorem transport_combine (p N s a b c d i : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hc : Γ ⊢[PRAAx] belongs p N s c) (hd : Γ ⊢[PRAAx] belongs p N s d)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    Γ ⊢[PRAAx] transportIndex p N s a b (transportIndex p N s c d i) ≐
      transportIndex p N s (product p N s a c) (product p N s d b) i := by
  have h := (transport_read _ _ _ _ _ _ f hc hd hi).andE₂
  exact index_congr _ _ _ ((change_congr _ _ _ (.eqRefl a) (.eqRefl b) h).eqTrans
    (combine _ _ _ _ _ _ _ _ f))

theorem transport_cancel (p N s a b c d i : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hc : Γ ⊢[PRAAx] belongs p N s c) (hd : Γ ⊢[PRAAx] belongs p N s d)
    (l : Γ ⊢[PRAAx] product p N s a c ≐ identity p N s)
    (r : Γ ⊢[PRAAx] product p N s d b ≐ identity p N s)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    Γ ⊢[PRAAx] transportIndex p N s a b (transportIndex p N s c d i) ≐ i := by
  have h := (transport_read _ _ _ _ _ _ f hc hd hi).andE₂
  have e := cancel_pair _ _ _ _ _ _ _ _ f (survivor_belongs _ _ _ _ f hi) l r
  exact (index_congr _ _ _ ((change_congr _ _ _ (.eqRefl a) (.eqRefl b) h).eqTrans e)).eqTrans
    (enumerate _ _ _ _ f.andE₁ f.andE₂.andE₂ hi).andE₂.andE₂

#print axioms survivor_belongs
#print axioms transport_read
#print axioms transport_combine
#print axioms transport_cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

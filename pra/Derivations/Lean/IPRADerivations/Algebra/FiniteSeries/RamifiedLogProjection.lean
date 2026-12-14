import IPRADerivations.Algebra.FiniteSeries.RamifiedLogSums
import IPRADerivations.Algebra.FiniteSeries.JetMapPair
import IPRADerivations.Foundations.QuotientCoordinates

/-! # Two surviving terms of the projected ramified sum

In the flattened square the pairs (1,0) and (1,1) have consecutive
indices d+1 and d+2. A coefficient map killing the other terms thus
retains just the sum of the two given actions. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.QuotientCoordinates (bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem outside_pair (i d : PTm n)
    (first : Γ ⊢[PRAAx] neg (i ≐ succ d)) (second : Γ ⊢[PRAAx] neg (i ≐ succ (succ d))) :
    Γ ⊢[PRAAx] quo i (succ d) ≐ zero ⋎ (le two (quo i (succ d)) ⋎ le two (rem i (succ d))) := by
  have div := (div_mod (Γ := Γ) i d).andE₁
  ipra_cases (lt_or_le (quo i (succ d)) two) as [small,large] with [first,second,div]
  · ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ small)) as [low,mid] with [first,second,div]
    · exact .orI₁ (le_antisymm (Common.le_of_lt_succ low) (zero_le _))
    ipra_rw [mid,Common.mul_one_right] at div
    ipra_cases (lt_or_le (rem i (succ d)) two) as [early,late] with [first,second,div]
    · ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ early)) as [z,o] with [first,second,div]
      · have e := le_antisymm (Common.le_of_lt_succ z) (zero_le _)
        exact .botE _ (first.impE (div.eqTrans ((congrAdd (.eqRefl _) e).eqTrans (add_zero _))))
      · exact .botE _ (second.impE (div.eqTrans ((congrAdd (.eqRefl _) o).eqTrans (by ipra_ring))))
    · exact .orI₂ (.orI₂ late)
  · exact .orI₂ (.orI₁ large)

variable [Coefficients]

def ramifiedOuterOff (f : PTm 2) (p h D I R S x N d ρ U V Y χ ω : PTm n) :=
  let t (z : PTm n) := Syn.shift (Syn.shift z)
  Fm.all (Fm.all (le (var 1) (t d) ⟶ le (var 0) (t d) ⟶
    (var 1 ≐ zero ⋎ (le two (var 1) ⋎ le two (var 0))) ⟶
    jetMap f (t N) (t x) (ramifiedOuterTerm (t p) (t h) (t D) (t R) (t S) (t N) (t ρ)
      (t U) (t V) (t Y) (t χ) (t ω) (var 1) (var 0)) ≐ jetZero (t p) (t I) (t N)))
omit [Coefficients] in
ipra_subst ramifiedOuterOff [subst_jetMap,subst_ramifiedOuterTerm,subst_jetZero,Syn.subst_shift,Syn.shift_subst]

theorem jet_map_ramified_outer_sum (f : PTm 2) (p h D I R S r s x N d ρ U V Y χ ω C A B Z : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p h) D R S p I r s x)
    (first : Γ ⊢[PRAAx] jetMap f N x (ramifiedOuterTerm p h D R S N ρ U V Y χ ω one zero) ≐
      jetAct p I r s N C A)
    (second : Γ ⊢[PRAAx] jetMap f N x (ramifiedOuterTerm p h D R S N ρ U V Y χ ω one one) ≐
      jetAct p I r s N B Z)
    (off : Γ ⊢[PRAAx] ramifiedOuterOff f p h D I R S x N d ρ U V Y χ ω) :
    Γ ⊢[PRAAx] jetMap f N x (ramifiedOuterSum p h D R S N d ρ U V Y χ ω) ≐
      jetAdd p I N (jetAct p I r s N C A) (jetAct p I r s N B Z) := by
  have live := Common.lt_succ_of_le hd
  have hit : Γ ⊢[PRAAx] lt (succ (succ d)) (succ d * succ d) :=
    lt_congr (by ipra_ring) (.eqRefl _) (Order.mul_add_lt_mul live live)
  refine jet_map_sum_pair_act f ramifiedOuterBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hom hit ?_ ?_ ?_
  · have a := div_mod_unique (z := succ d) (q := one) (r := zero)
      (by ipra_ring) (Common.lt_succ_of_le (Γ := Γ) (zero_le d))
    refine (jet_map_congr f _ _ (ramified_outer_at _ _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
    ipra_rw [a.andE₁,a.andE₂] using [subst_jetMap,subst_ramifiedOuterTerm]
    exact first
  · have b := div_mod_unique (z := succ (succ d)) (q := one) (r := one) (by ipra_ring) live
    refine (jet_map_congr f _ _ (ramified_outer_at _ _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
    ipra_rw [b.andE₁,b.andE₂] using [subst_jetMap,subst_ramifiedOuterTerm]
    exact second
  · ipra_enter [hi,left,right] with [off] using [subst_ramifiedOuterOff,subst_jetMap,
      subst_ramifiedOuterData,subst_jetZero,subst_inst2]
    ipra_scope i sh Δ shifting [d]
    have pair := bounds _ _ _ hi
    have out := outside_pair i d' left right
    refine (jet_map_congr f _ _ (ramified_outer_at _ _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
    unfold ramifiedOuterOff at off
    have row := Prf.allE (rem i (succ d')) (Prf.allE (quo i (succ d')) off)
    simp [Syn.subst_subst,Syn.subst_shift,Syn.up_succ,Syn.inst_zero,
      subst_jetMap,subst_ramifiedOuterTerm,subst_jetZero] at row
    exact ((row.impE (Common.le_of_lt_succ pair.andE₁)).impE
      (Common.le_of_lt_succ pair.andE₂)).impE out

#print axioms subst_ramifiedOuterOff
#print axioms jet_map_ramified_outer_sum

end LeanProofs.IPRA.Algebra.FiniteSeries

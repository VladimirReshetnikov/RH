import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.Search
import IPRADerivations.Core.BinderTactics

/-! The largest root whose square divides a positive number is found
by scanning candidates in descending order. Its cofactor has no
nontrivial square divisor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.MaximalSquareFactor

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_le' pos_of_eq_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def remainderBody : PTm 2 :=
  rem (var 1) (monus (var 1) (var 0) * monus (var 1) (var 0))

private def firstIndex (m : PTm n) : PTm n := Search.mu remainderBody m m

/-- The maximal positive root of a square divisor. -/
def squareRoot (m : PTm n) : PTm n := monus m (firstIndex m)

/-- The cofactor left after removing the maximal square divisor. -/
def kernel (m : PTm n) : PTm n := quo m (squareRoot m * squareRoot m)

ipra_subst firstIndex [Search.mu]
ipra_subst squareRoot
ipra_subst kernel

private theorem body_at (m i : PTm n) :
    inst2 remainderBody i m = rem m (monus m i * monus m i) := by
  simp [inst2, remainderBody]

private theorem first_found (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lt (firstIndex m) m ⋏ dvd (squareRoot m * squareRoot m) m := by
  have hp := Common.pos_of_one_le hm
  have witness : Γ ⊢[PRAAx] monus m (pred m) ≐ one :=
    Common.monus_of_eq (hp.eqTrans (succ_eq_add_one (pred m)))
  have divides : Γ ⊢[PRAAx] dvd (one*one) m :=
    dvd_of_eq' (Common.pos_mul (Common.pos_of_one_le (le_refl one)) (Common.pos_of_one_le (le_refl one)))
      (by ipra_ring : Γ ⊢[PRAAx] m ≐ (one*one)*m)
  have hit : Γ ⊢[PRAAx] inst2 remainderBody (pred m) m ≐ zero := by
    rw [body_at]
    exact dvd_congr_left (congrMul witness witness).eqSymm divides
  have found := Search.search_found (f := remainderBody) hit (le_congr (.eqRefl _) hp.eqSymm (le_refl _))
  have hitFirst := found.andE₂.andE₁
  change Γ ⊢[PRAAx] inst2 remainderBody (firstIndex m) m ≐ zero at hitFirst
  rw [body_at] at hitFirst
  exact .andI found.andE₁ hitFirst

theorem square_divisor (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] (m ≐ kernel m*(squareRoot m*squareRoot m)) ⋏
      le one (kernel m) ⋏ le one (squareRoot m) := by
  have found := first_found m hm
  have rootPos := Common.one_le_monus_of_lt (firstIndex m) m found.andE₁
  have root := Common.pos_of_one_le rootPos
  have read := eq_of_dvd' (Common.pos_mul root root) found.andE₂
  have core := Common.one_le_of_pos (pos_of_eq_mul (Common.pos_of_one_le hm) read)
  exact .andI (read.eqTrans (mul_comm _ _)) (.andI core rootPos)

/-- Every positive root of a square divisor is bounded by the
root selected by the descending search. -/
theorem maximal (m b : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b)
    (divides : Γ ⊢[PRAAx] dvd (b*b) m) : Γ ⊢[PRAAx] le b (squareRoot m) := by
  let i := monus m b
  have bp := Common.pos_of_one_le hb
  have hsq := dvd_le' (Common.pos_mul bp bp) divides (Common.pos_of_one_le hm)
  have hbm := le_trans (le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b hb)) hsq
  have complement := eq_add_of_le hbm
  have atCandidate := Common.monus_monus_of_le hbm
  have hit : Γ ⊢[PRAAx] inst2 remainderBody i m ≐ zero := by
    rw [body_at]
    exact dvd_congr_left (congrMul atCandidate atCandidate).eqSymm divides
  have below : Γ ⊢[PRAAx] lt i m :=
    le_congr ((add_comm one i).eqTrans (succ_eq_add_one i).eqSymm) complement.eqSymm (add_le_add_right i hb)
  have first : Γ ⊢[PRAAx] le (firstIndex m) i :=
    (Search.search_found (f := remainderBody) hit below).andE₂.andE₂
  let excess := monus i (firstIndex m)
  have split : Γ ⊢[PRAAx] m ≐ firstIndex m+(b+excess) :=
    complement.eqTrans ((congrAdd (.eqRefl b) (eq_add_of_le first)).eqTrans (by ipra_ring))
  exact le_of_eq_add (Common.monus_of_eq split)

/-- A square divisor of the cofactor would give a strictly larger
positive root of a square divisor of the original number. -/
theorem no_square_divisor (m c : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] le two c) :
    Γ ⊢[PRAAx] neg (dvd (c*c) (kernel m)) := by
  change Γ ⊢[PRAAx] dvd (c*c) (kernel m) ⟶ Fm.bot
  ipra_enter [divides] with [hm, hc]
  let b := squareRoot m
  let d := kernel m
  let w := quo d (c*c)
  have fields := square_divisor m hm
  have hB := fields.andE₂.andE₂
  have hC := le_trans Common.one_le_two hc
  have pc := Common.pos_of_one_le hC
  have extra : _ ⊢[PRAAx] d ≐ (c*c)*w := eq_of_dvd' (Common.pos_mul pc pc) divides
  have bigger : _ ⊢[PRAAx] le one (c*b) := Common.one_le_mul c b hC hB
  have square := Common.pos_mul (Common.pos_of_one_le bigger) (Common.pos_of_one_le bigger)
  have witness : _ ⊢[PRAAx] m ≐ (c*b)*(c*b)*w :=
    fields.andE₁.eqTrans ((congrMul extra (.eqRefl (b*b))).eqTrans (by ipra_ring))
  have newDivides := dvd_of_eq' square witness
  have bound := maximal m (c*b) hm bigger newDivides
  have strict := lt_congr (one_mul b) (.eqRefl _) (Order.mul_lt_mul_right hB hc)
  exact lt_irrefl b _ (lt_of_lt_of_le strict bound)

/-- A nonsquare input has a nontrivial squarefree cofactor. -/
theorem kernel_nontrivial (m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (nonsquare : Γ ⊢[PRAAx] neg (m ≐ isqrt m*isqrt m)) :
    Γ ⊢[PRAAx] le two (kernel m) := by
  let b := squareRoot m
  let d := kernel m
  have fields := square_divisor m hm
  refine .orE (lt_or_le one d) Prf.hyp0 ?_
  ipra_branch small with [fields, nonsquare]
  let Δ := le d one :: Γ
  have dOne := le_antisymm small fields.andE₂.andE₁
  have square : Δ ⊢[PRAAx] m ≐ b*b :=
    fields.andE₁.eqTrans ((congrMul dOne (.eqRefl _)).eqTrans (one_mul _))
  have step := succ_eq_add_one (Γ := Δ) b
  have upper := lt_congr (.eqRefl _) (congrMul step step) (Common.sq_lt_sq (le_refl (succ b)))
  have read := isqrt_unique (le_congr (.eqRefl _) square.eqSymm (le_refl _))
    (lt_congr square.eqSymm (.eqRefl _) upper)
  exact .botE _ (nonsquare.impE (square.eqTrans (congrMul read.eqSymm read.eqSymm)))

#print axioms square_divisor
#print axioms maximal
#print axioms no_square_divisor
#print axioms kernel_nontrivial

end LeanProofs.IPRA.AnalyticNumberTheory.MaximalSquareFactor

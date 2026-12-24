import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceTable
import IPRADerivations.Core.InductTactics

/-! # Difference tables for powers of a signed affine function

Repeat the same factor k times in the product table. The table stores
the signed power, with absolute value applied only to the output.
The ambient degree d can exceed k. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr zabs_mul zabs_ofNat)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RowVariation (entry subst_entry differences)

private def repeated (a : ZT 1) : ZT 2 := ⟨inst1 a.pos (var 1),inst1 a.neg (var 1)⟩

def powerTable (a b : ZT 1) (d k : PTm 1) := table (repeated a) (repeated b) d k

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem independent (a : ZT 1) (k y : PTm n) :
    entry (repeated a) k y = entry (repeated a) zero y := by
  simp only [entry,repeated,inst2,subst_inst1,Syn.subst_var,Matrix.cons_val_one]

private theorem value_at (a : ZT 1) (k : PTm 1) :
    entry (repeated a) k (var 0) = a := by
  simp only [entry,repeated,inst2,subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]

private theorem power_step (a b : ZT 1) {d k i y : PTm n}
    (h : Γ ⊢[PRAAx] zabs (D (repeated a) (repeated b) d k zero i y) ≐
      pw (zabs (entry (repeated a) zero y + ZT.ofNat i * entry (repeated b) zero y)) k) :
    Γ ⊢[PRAAx] zabs (D (repeated a) (repeated b) d (succ k) zero i y) ≐
      pw (zabs (entry (repeated a) zero y + ZT.ofNat i * entry (repeated b) zero y)) (succ k) := by
  have e := product_succ (Γ := Γ) (repeated a) (repeated b) d k i y
  rw [independent a k y,independent b k y] at e
  exact (zabs_congr (ZT.toZ_eq e)).eqTrans ((zabs_mul _ _).eqTrans
    ((congrMul (.eqRefl _) h).eqTrans ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm)))

private theorem product_power (a b : ZT 1) (d k i y : PTm n) :
    Γ ⊢[PRAAx] zabs (D (repeated a) (repeated b) d k zero i y) ≐
      pw (zabs (entry (repeated a) zero y + ZT.ofNat i * entry (repeated b) zero y)) k := by
  ipra_induct k using [subst_zabs,subst_D,subst_entry,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,pw]
  · exact (zabs_congr (ZT.toZ_eq (product_zero (repeated a) (repeated b) d i y))).eqTrans
      ((zabs_ofNat one).eqTrans (pw_zero _).eqSymm)
  · ipra_step [ih] using [subst_zabs,subst_D,subst_entry,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,pw]
    exact power_step a b ih

variable {Δ : List (Fm PTm 1)}

theorem power_value (a b : ZT 1) (d k i : PTm 1) :
    Δ ⊢[PRAAx] zabs (entry (powerTable a b d k) zero (pairT i (var 0))) ≐
      pw (zabs (a + ZT.ofNat i * b)) k := by
  have p := product_power (Γ := Δ) a b d k i (var 0)
  rw [value_at,value_at] at p
  exact (zabs_congr (ZT.toZ_eq (at_position (repeated a) (repeated b) d k zero i))).eqTrans p

theorem linear_value (a b : ZT 1) (d i : PTm 1) :
    Δ ⊢[PRAAx] ZT.eq (entry (powerTable a b d one) zero (pairT i (var 0)))
      (a + ZT.ofNat i * b) := by
  have e := product_succ (Γ := Δ) (repeated a) (repeated b) d zero i (var 0)
  rw [value_at,value_at] at e
  unfold powerTable
  ipra_zlc at_position (repeated a) (repeated b) d one zero i + e +
    ZT.toZ Δ (a + ZT.ofNat i * b) * product_zero (repeated a) (repeated b) d i (var 0)

theorem power_differences {M : PRAModel} {x : M.V} {d k : PTm 1} (a b : ZT 1) (N : PTm 1)
    (hk : le k d ∈ theory M x) : differences M x (powerTable a b d k) d N :=
  table_differences (repeated a) (repeated b) N hk

#print axioms power_value
#print axioms linear_value
#print axioms power_differences

end LeanProofs.IPRA.Analysis.AffineDifference

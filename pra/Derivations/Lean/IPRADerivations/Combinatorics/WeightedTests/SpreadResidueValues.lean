import IPRADerivations.Combinatorics.WeightedTests.SpreadResiduePairing

/-! # The two orientations of a residue pairing

The relative weight need only agree in the two orientations.
No choice of integral coordinates for a Gram factor is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit

open_ipra
open SpreadPositiveGram (dot subst_dot)
open SpreadResidueGram (matrix gain loss entry)
open SpreadResidueKernel (balance range wave)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stabilizes (X : PTm 2) (s y : PTm n) := eqb (inst2 X s y) (inst2 X zero y)

def evaluate (D X Y : PTm 2) (s y : PTm n) :=
  inst2 D (inst2 X zero y) (inst2 Y s y)

def data (N q R u y : PTm n) := pairT (pairT N q) (pairT R (pairT u y))

def credit (w X Y : PTm 2) (N q R s u y : PTm n) :=
  q*gain N q R (stabilizes X s y) (stabilizes Y s y)*inst2 w s u

def debit (w D X Y : PTm 2) (q R s u y : PTm n) :=
  q*loss q R (evaluate D X Y s y)*inst2 w s u

ipra_subst stabilizes
ipra_subst evaluate
ipra_subst data
ipra_subst credit [gain]
ipra_subst debit [loss]

def credits (w X Y : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  credit w X Y (fstT a) (sndT a) (fstT b) (var 0) (fstT (sndT b)) (sndT (sndT b))

def debits (w D X Y : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  debit w D X Y (sndT a) (fstT b) (var 0) (fstT (sndT b)) (sndT (sndT b))

theorem credit_at (w X Y : PTm 2) (N q R s u y : PTm n) :
    Γ ⊢[PRAAx] inst2 (credits w X Y) s (data N q R u y) ≐ credit w X Y N q R s u y := by
  ipra_eval [credits,subst_credit,data]

theorem debit_at (w D X Y : PTm 2) (N q R s u y : PTm n) :
    Γ ⊢[PRAAx] inst2 (debits w D X Y) s (data N q R u y) ≐ debit w D X Y q R s u y := by
  ipra_eval [debits,subst_debit,data]

def compatible (D X Y : PTm 2) (N q g h s y : PTm n) : Fm PTm n :=
  lt (inst2 X g y) N ⋏ range (wave D) N q (inst2 Y g y) ⋏
  balance D N q (inst2 Y g y) (inst2 Y h y) ⋏
  (stabilizes X s y ≐ eqb (inst2 X h y) (inst2 X g y)) ⋏
  (stabilizes Y s y ≐ eqb (inst2 Y h y) (inst2 Y g y)) ⋏
  (evaluate D X Y s y ≐ inst2 D (inst2 X g y) (inst2 Y h y))

ipra_subst compatible

theorem pair_values (w D X Y : PTm 2) (N q R g h s t u y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (same : Γ ⊢[PRAAx] inst2 w s u ≐ inst2 w t u)
    (a : Γ ⊢[PRAAx] compatible D X Y N q g h s y)
    (b : Γ ⊢[PRAAx] compatible D X Y N q h g t y) :
    let z := pairT R (pairT q y)
    let B := matrix D X Y
    let v := data N q R u y
    ZT.toZ Γ ⟨inst2 (credits w X Y) s v,
      inst2 (debits w D X Y) s v + inst2 (debits w D X Y) t v⟩ =
      ZT.toZ Γ (ZT.ofNat (inst2 w s u) * dot B B (N*q) g h z z) := by
  have eq := natEq same
  have r := a.andE₂.andE₂
  have c : Γ ⊢[PRAAx] inst2 (credits w X Y) s (data N q R u y) ≐
      q*gain N q R (eqb (inst2 X h y) (inst2 X g y)) (eqb (inst2 Y h y) (inst2 Y g y))*inst2 w s u := by
    refine (credit_at _ _ _ _ _ _ _ _ _).eqTrans ?_
    unfold credit gain
    ipra_rw [r.andE₂.andE₁,r.andE₂.andE₂.andE₁] using [subst_stabilizes]
  have d : Γ ⊢[PRAAx] inst2 (debits w D X Y) s (data N q R u y) +
      inst2 (debits w D X Y) t (data N q R u y) ≐
      q*loss q R (inst2 D (inst2 X g y) (inst2 Y h y))*inst2 w s u +
      q*loss q R (inst2 D (inst2 X h y) (inst2 Y g y))*inst2 w t u := by
    refine (congrAdd (debit_at w D X Y N q R s u y) (debit_at w D X Y N q R t u y)).eqTrans ?_
    unfold debit loss
    ipra_rw [r.andE₂.andE₂.andE₂,b.andE₂.andE₂.andE₂.andE₂.andE₂] using [subst_evaluate]
  refine (congrArg₂ (· - ·) (natEq c) (natEq d)).trans ?_
  rw [ZT.toZ_mul,ZT.toZ_ofNat,entry D X Y N q R g h y hq a.andE₁
    b.andE₁ a.andE₂.andE₁ b.andE₂.andE₁ r.andE₁]
  simp only [gain,loss,ZT.toZ,Q.mk_add,Q.mk_mul,map_add,map_mul,eq]
  ring

#print axioms pair_values

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit

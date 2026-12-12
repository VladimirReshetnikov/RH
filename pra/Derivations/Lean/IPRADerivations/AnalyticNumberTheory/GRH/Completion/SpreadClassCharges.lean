import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassIncidence

/-! Price rows at one level separately. Constant restrictions give
an ordinary support count. A canceling direction is free. When
both restrictions vary, the count concerns the matching zero
positions and its price drops by a factor of J-1. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianPositiveRealArithmetic (positive_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (rowBody row_body_at)
open GaussianRationalPermutationSum (contract)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def support (Y s m : PTm 2) (g N G x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst3 (entry Y s) (Syn.shift g) (var 0) (Syn.shift (table G x y)) ≐
      naturalPoint (inst2 m (var 0) (Syn.shift z)))

theorem support_price (Y s m : PTm 2) (g N G x y z D A : PTm n)
    (h : Γ ⊢[PRAAx] support Y s m g N G x y z)
    (leA : Γ ⊢[PRAAx] le (D*ap2 (sumF m) N z) A) :
    Γ ⊢[PRAAx] price A D (sum (rowBody (entry Y s)) N (baseRow g G x y)) := by
  have e : Γ ⊢[PRAAx] sum (rowBody (entry Y s)) N (baseRow g G x y) ≐ sum (lift m) N z := by
    ipra_qsum_congr [hi] using [baseRow]
    rw [lift_at]
    simpa only [Syn.shift,subst_table] using h.allOpen.wk.impE hi
  have eq := (qmul_congr (.eqRefl (naturalPoint D)) (e.eqTrans (count _ _ _))).eqTrans (natural_point_mul _ _)
  exact positive_congr (qsub_congr (.eqRefl _) eq.eqSymm) (SpreadGramError.natural_order _ _ leA)

structure Lines where
  shift : PTm 2
  undo : PTm 2
  u : PTm 2
  v : PTm 2
  mark : PTm 2
  left : PTm 2
  right : PTm 2
  charge : PTm 2
  multiply : PTm 2
  divide : PTm 2

namespace Lines

variable (a : Lines)

def varying (Y s : PTm 2) (g N G x y J d e z : PTm n) :=
  (gcd d J ≐ one) ⋏ (gcd e J ≐ one) ⋏
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    contract a.shift a.undo (Syn.shift N) (pairT (var 0) (Syn.shift (baseRow g G x y)))) ⋏
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    covered Y s a.shift (Syn.shift g) (var 0) (Syn.shift G) (Syn.shift x) (Syn.shift y) (Syn.shift J)
      (Syn.shift d) (inst2 a.u (var 0) (Syn.shift z)) (Syn.shift e) (inst2 a.v (var 0) (Syn.shift z))
      (inst2 a.mark (var 0) (Syn.shift z)))

def check (Y s : PTm 2) (g N G x y J z : PTm n) :=
  let A := inst2 a.charge g z
  let w := pairT g z
  let C := ap2 (sumF a.mark) N w
  canceling (rowBody (entry Y s)) a.shift a.undo N J (baseRow g G x y) ⋎
    (support Y s a.mark g N G x y w ⋏ le (pred J*pred J*C) A) ⋎
    (a.varying Y s g N G x y J (inst2 a.left g z) (inst2 a.right g z) w ⋏ le (pred J*C) A)

theorem row_price (Y s : PTm 2) (g N G x y J z : PTm n)
    (hj : Γ ⊢[PRAAx] le two J) (h : Γ ⊢[PRAAx] a.check Y s g N G x y J z) :
    Γ ⊢[PRAAx] price (inst2 a.charge g z) (pred J*pred J)
      (sum (rowBody (entry Y s)) N (baseRow g G x y)) := by
  dsimp only [check] at h
  ipra_cases h as [cancel,paid] with [hj]
  · exact free _ _ _ _ _ _ _ _ cancel
  ipra_cases paid as [fixed,live] with [hj]
  · exact support_price _ _ _ _ _ _ _ _ _ _ _ fixed.andE₁ fixed.andE₂
  · have rows := live.andE₁
    unfold varying at rows
    ipra_rcases rows as ⟨hd,he,perms,lines⟩
    exact increase (incidence _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj hd he perms lines) live.andE₂

#print axioms row_price

end Lines
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

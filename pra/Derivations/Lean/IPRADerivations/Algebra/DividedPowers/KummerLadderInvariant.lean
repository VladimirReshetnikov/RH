import IPRADerivations.Algebra.DividedPowers.KummerLadderEval

/-! # The evaluation invariant of the Kummer ladder as a formula

`pairEvalFm … t x P` says `t · (ev V − x · ev B) = 0` for the pair `P = (B, V)`,
with `ev` the evaluation at the formal first coordinate (`pair_eval_iff`).
`KummerFacts m` collects the three relations used by the step from index `m`:
doubling at `m`, Kummer's adjacent relation at `m`, and doubling at `m + 1`
(`kummer_facts_zero`, `kummer_facts_succ`). -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer (middle)
open Coefficients TableRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- `t · (ev V − x · ev B) = 0` for `P = (B, V)`, at length `d + 1`. -/
def pairEvalFm (q F R S d a t x P : PTm n) : Fm PTm n :=
  jetAct q F R S (succ d) (coeffUnit q F R S)
      (jetMul q F R S (succ d) t
        (jetAdd q F (succ d) (evalJet q F R S d (succ d) (cubicIteration q F R S d a d) (sndT P))
          (jetScale q F (succ d) (pred q)
            (jetMul q F R S (succ d) x (evalJet q F R S d (succ d) (cubicIteration q F R S d a d) (fstT P)))))) ≐
    jetAct q F R S (succ d) (coeffUnit q F R S) (jetZero q F (succ d))
omit [Coefficients] in
ipra_subst pairEvalFm [subst_jetAct,subst_coeffUnit,subst_jetMul,subst_jetAdd,subst_evalJet,
  subst_cubicIteration,subst_jetScale,subst_jetZero]

theorem xof_congr (q F R S d a : PTm n) {m m' : PTm n} (e : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] xOf q F R S d a m ≐ xOf q F R S d a m' := by
  ipra_rw [e] using [subst_xOf]

variable [ModularCoefficients]

theorem pair_eval_iff (c : TableContext Γ) (a t x P : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) (cubicIteration c.q c.F c.R c.S c.N a c.N) one) :
    (Γ ⊢[PRAAx] pairEvalFm c.q c.F c.R c.S c.N a t x P) ↔
      ofJet (atLength c (succ c.N)) t * (evaluation c _ low (ofJet (atLength c (succ c.N)) (sndT P)) -
        ofJet (atLength c (succ c.N)) x * evaluation c _ low (ofJet (atLength c (succ c.N)) (fstT P))) = 0 := by
  let b := atLength c (succ c.N)
  have e : ofJet b (jetMul c.q c.F c.R c.S (succ c.N) t
      (jetAdd c.q c.F (succ c.N) (evalJet c.q c.F c.R c.S c.N (succ c.N) (cubicIteration c.q c.F c.R c.S c.N a c.N) (sndT P))
        (jetScale c.q c.F (succ c.N) (pred c.q) (jetMul c.q c.F c.R c.S (succ c.N) x
          (evalJet c.q c.F c.R c.S c.N (succ c.N) (cubicIteration c.q c.F c.R c.S c.N a c.N) (fstT P)))))) =
      ofJet b t * (evaluation c _ low (ofJet b (sndT P)) - ofJet b x * evaluation c _ low (ofJet b (fstT P))) := by
    rw [of_jet_mul b, of_jet_add b, of_jet_neg b, of_jet_mul b, evaluation_jet, evaluation_jet, sub_eq_add_neg]
  unfold pairEvalFm
  constructor
  · intro h
    rw [← e, ← of_jet_zero b]
    exact (of_jet_eq b).2 h
  · intro h
    refine (of_jet_eq b).1 ?_
    rw [e, of_jet_zero b]
    exact h

/-- The three relations used by a step of the ladder from index `m`, for the first
coordinates `x_j` of `[j]P`. -/
def KummerFacts (c : TableContext Γ) (a m : PTm n) : Prop :=
  let b := atLength c (succ c.N)
  let x := fun j => ofJet b (xOf c.q c.F c.R c.S c.N a j)
  let U := ofJet b (cubicIteration c.q c.F c.R c.S c.N a c.N)
  (x (m + m) * (1 - x m * x m) ^ 2 = middle (constant b a) (x m) (x m)) ∧
  (x (succ (m + m)) * U * (1 - x (succ m) * x m) ^ 2 = (x (succ m) - x m) ^ 2) ∧
  (x (succ (succ (m + m))) * (1 - x (succ m) * x (succ m)) ^ 2 =
    middle (constant b a) (x (succ m)) (x (succ m)))

theorem kummer_facts_zero (c : TableContext Γ) (a h m : PTm n) (hq : Γ ⊢[PRAAx] c.q ≐ succ (h + h))
    (hN : Γ ⊢[PRAAx] le one c.N) (hm : Γ ⊢[PRAAx] m ≐ zero) : KummerFacts c a m := by
  let b := atLength c (succ c.N)
  have x0 : ofJet (atLength c (succ c.N)) (xOf c.q c.F c.R c.S c.N a (m + m)) = 0 := by
    rw [of_jet_congr b ((xof_congr _ _ _ _ _ _ ((congrAdd hm hm).eqTrans (add_zero zero))).eqTrans
      (xof_zero _ _ _ _ _ _)), of_jet_zero b]
  have xm : ofJet (atLength c (succ c.N)) (xOf c.q c.F c.R c.S c.N a (m)) = 0 := by
    rw [of_jet_congr b ((xof_congr _ _ _ _ _ _ hm).eqTrans (xof_zero _ _ _ _ _ _)), of_jet_zero b]
  have y0 : ofJet (atLength c (succ c.N)) (fstT (formalMultiple c.q c.F c.R c.S c.N a (zero))) = ofJet (atLength c (succ c.N)) (cubicIteration c.q c.F c.R c.S c.N a c.N) :=
    of_jet_congr b ((congrFst (point_iteration_zero _ _ _ _ _ _ _ _)).eqTrans (fst_pair _ _))
  have x1 : ofJet (atLength c (succ c.N)) (xOf c.q c.F c.R c.S c.N a (succ m)) = ofJet (atLength c (succ c.N)) (fstT (formalMultiple c.q c.F c.R c.S c.N a (zero))) :=
    of_jet_congr b ((xof_congr _ _ _ _ _ _ (congrSucc hm)).eqTrans (xof_succ _ _ _ _ _ _ _))
  have x21 : ofJet (atLength c (succ c.N)) (xOf c.q c.F c.R c.S c.N a (succ (m + m))) = ofJet (atLength c (succ c.N)) (fstT (formalMultiple c.q c.F c.R c.S c.N a (zero))) :=
    of_jet_congr b ((xof_congr _ _ _ _ _ _ (congrSucc ((congrAdd hm hm).eqTrans (add_zero zero)))).eqTrans
      (xof_succ _ _ _ _ _ _ _))
  have x22 : ofJet (atLength c (succ c.N)) (xOf c.q c.F c.R c.S c.N a (succ (succ (m + m)))) = ofJet (atLength c (succ c.N)) (fstT (formalMultiple c.q c.F c.R c.S c.N a (succ (zero + zero)))) :=
    of_jet_congr b ((xof_congr _ _ _ _ _ _ (congrSucc (congrSucc ((congrAdd hm hm))))).eqTrans
      (xof_succ _ _ _ _ _ _ _))
  have kd := formal_kummer_double c a h zero hq hN
  unfold KummerFacts
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [x0, xm]; unfold middle; ring
  · rw [x21, xm, x1, y0]; ring
  · rw [x22, x1]; exact kd

theorem kummer_facts_succ (c : TableContext Γ) (a h m s : PTm n) (hq : Γ ⊢[PRAAx] c.q ≐ succ (h + h))
    (hN : Γ ⊢[PRAAx] le one c.N) (hm : Γ ⊢[PRAAx] m ≐ succ s) : KummerFacts c a m := by
  let b := atLength c (succ c.N)
  have xm : ofJet (atLength c (succ c.N)) (xOf c.q c.F c.R c.S c.N a (m)) = ofJet (atLength c (succ c.N)) (fstT (formalMultiple c.q c.F c.R c.S c.N a (s))) :=
    of_jet_congr b ((xof_congr _ _ _ _ _ _ hm).eqTrans (xof_succ _ _ _ _ _ _ _))
  have xm1 : ofJet (atLength c (succ c.N)) (xOf c.q c.F c.R c.S c.N a (succ m)) = ofJet (atLength c (succ c.N)) (fstT (formalMultiple c.q c.F c.R c.S c.N a (succ s))) :=
    of_jet_congr b ((xof_congr _ _ _ _ _ _ (congrSucc hm)).eqTrans (xof_succ _ _ _ _ _ _ _))
  have x2m : ofJet (atLength c (succ c.N)) (xOf c.q c.F c.R c.S c.N a (m + m)) = ofJet (atLength c (succ c.N)) (fstT (formalMultiple c.q c.F c.R c.S c.N a (succ (s + s)))) :=
    of_jet_congr b ((xof_congr _ _ _ _ _ _ ((congrAdd hm hm).eqTrans
      (show Γ ⊢[PRAAx] succ s + succ s ≐ succ (succ (s + s)) by ipra_ring))).eqTrans (xof_succ _ _ _ _ _ _ _))
  have x2m1 : ofJet (atLength c (succ c.N)) (xOf c.q c.F c.R c.S c.N a (succ (m + m))) = ofJet (atLength c (succ c.N)) (fstT (formalMultiple c.q c.F c.R c.S c.N a (succ (succ s + s)))) :=
    of_jet_congr b ((xof_congr _ _ _ _ _ _ (congrSucc ((congrAdd hm hm).eqTrans
      (show Γ ⊢[PRAAx] succ s + succ s ≐ succ (succ s + s) by ipra_ring)))).eqTrans (xof_succ _ _ _ _ _ _ _))
  have x2m2 : ofJet (atLength c (succ c.N)) (xOf c.q c.F c.R c.S c.N a (succ (succ (m + m)))) = ofJet (atLength c (succ c.N)) (fstT (formalMultiple c.q c.F c.R c.S c.N a (succ (succ s + succ s)))) :=
    of_jet_congr b ((xof_congr _ _ _ _ _ _ (congrSucc (congrSucc (congrAdd hm hm)))).eqTrans
      (xof_succ _ _ _ _ _ _ _))
  have kd := formal_kummer_double c a h s hq hN
  have ka := formal_kummer_adjacent c a h s hq hN
  have kd' := formal_kummer_double c a h (succ s) hq hN
  unfold KummerFacts
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [x2m, xm]; exact kd
  · rw [x2m1, xm1, xm]; exact ka
  · rw [x2m2, xm1]; exact kd'

#print axioms pair_eval_iff
#print axioms kummer_facts_zero
#print axioms kummer_facts_succ

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

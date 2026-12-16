import IPRADerivations.Algebra.DividedPowers.FormalAdditivity

/-! # The point iteration is additive up to `T`-torsion

For the formal point `P` at length `d + 1` and multiples `[j+1]P`
(`formalMultiple`), `[m+1]P + [k+1]P` is near `[m+k+2]P` (`additive`): equal first
coordinates, and second coordinates differing by a jet killed by `T`. The
induction on `k` runs in the theory (`ipra_induct`) on the quantifier-free
formula `additiveFm`; its step is `near_step` in the jet ring.

The first coordinates agree exactly, which is what the Kummer recursion for the
numerator of the multiplication map uses. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients TableRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- `(X, Y)` and `(X', Y')` agree in the first coordinate and up to `T`-torsion in the second. -/
def nearFm (q F R S N X Y X' Y' : PTm n) : Fm PTm n :=
  (jetAct q F R S N (coeffUnit q F R S) X ≐ jetAct q F R S N (coeffUnit q F R S) X') ⋏
    (jetAct q F R S N (coeffUnit q F R S)
        (jetMul q F R S N (indeterminateJet q F R S N) (jetAdd q F N Y (jetScale q F N (pred q) Y'))) ≐
      jetAct q F R S N (coeffUnit q F R S) (jetZero q F N))
omit [Coefficients] in
ipra_subst nearFm [subst_jetAct,subst_coeffUnit,subst_jetMul,subst_indeterminateJet,subst_jetAdd,
  subst_jetScale,subst_jetZero]

/-- The multiple `[k+1]P` of the formal point at length `d + 1`. -/
def formalMultiple (q F R S d a k : PTm n) : PTm n :=
  pointIteration q F R S (succ d) a (cubicIteration q F R S d a d) (indeterminateJet q F R S (succ d)) k
omit [Coefficients] in
ipra_subst formalMultiple [subst_pointIteration,subst_cubicIteration,subst_indeterminateJet]

/-- `[m+1]P + [k+1]P` is near `[m+k+2]P`. -/
def additiveFm (q F R S d a m k : PTm n) : Fm PTm n :=
  nearFm q F R S (succ d)
    (addX q F R S (succ d) a (fstT (formalMultiple q F R S d a m)) (sndT (formalMultiple q F R S d a m))
      (fstT (formalMultiple q F R S d a k)) (sndT (formalMultiple q F R S d a k)))
    (addY q F R S (succ d) a (fstT (formalMultiple q F R S d a m)) (sndT (formalMultiple q F R S d a m))
      (fstT (formalMultiple q F R S d a k)) (sndT (formalMultiple q F R S d a k)))
    (fstT (formalMultiple q F R S d a (succ (m + k)))) (sndT (formalMultiple q F R S d a (succ (m + k))))
omit [Coefficients] in
ipra_subst additiveFm [subst_nearFm,subst_formalMultiple,subst_addX,subst_addY]

variable [ModularCoefficients]

theorem near_iff (c : TableContext Γ) (X Y X' Y' : PTm n) :
    (Γ ⊢[PRAAx] nearFm c.q c.F c.R c.S c.N X Y X' Y') ↔
      (ofJet c X = ofJet c X' ∧
        ofJet c (indeterminateJet c.q c.F c.R c.S c.N) * (ofJet c Y - ofJet c Y') = 0) := by
  have e : ofJet c (jetMul c.q c.F c.R c.S c.N (indeterminateJet c.q c.F c.R c.S c.N)
      (jetAdd c.q c.F c.N Y (jetScale c.q c.F c.N (pred c.q) Y'))) =
        ofJet c (indeterminateJet c.q c.F c.R c.S c.N) * (ofJet c Y - ofJet c Y') := by
    rw [of_jet_mul, of_jet_add, of_jet_neg, sub_eq_add_neg]
  unfold nearFm
  constructor
  · intro h
    refine ⟨(of_jet_eq c).2 h.andE₁, ?_⟩
    rw [← e, ← of_jet_zero c]
    exact (of_jet_eq c).2 h.andE₂
  · rintro ⟨h1, h2⟩
    refine .andI ((of_jet_eq c).1 h1) ((of_jet_eq c).1 ?_)
    rw [e, of_jet_zero c]
    exact h2

/-- Two solutions of the same cleared equation with a unit denominator agree. -/
theorem cleared_unique {A : Type*} [CommRing A] {D X X' M : A} {k : ℕ} (u : IsUnit D)
    (h : D ^ k * X = M) (h' : D ^ k * X' = M) : X = X' :=
  (u.pow k).mul_left_cancel (h.trans h'.symm)

theorem den_unit_of_initial (c : TableContext Γ) (x z : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F) : IsUnit (Euler.den (ofJet c x) (ofJet c z)) :=
  IsUnit.of_mul_eq_one _ ((_root_.mul_comm _ _).trans (inverse_product c x z hn hx))

/-- The step of the formal point: `[k+2]P = P + [k+1]P`. -/
theorem formal_multiple_succ (q F R S d a k : PTm n) :
    Γ ⊢[PRAAx] formalMultiple q F R S d a (succ k) ≐
      addPair q F R S (succ d) a (cubicIteration q F R S d a d) (indeterminateJet q F R S (succ d))
        (formalMultiple q F R S d a k) :=
  point_iteration_succ _ _ _ _ _ _ _ _ _

theorem formal_multiple_congr (q F R S d a : PTm n) {k k' : PTm n} (e : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] formalMultiple q F R S d a k ≐ formalMultiple q F R S d a k' := by
  ipra_rw [e] using [subst_formalMultiple]

theorem additive_zero (c : TableContext Γ) (a m : PTm n) :
    Γ ⊢[PRAAx] additiveFm c.q c.F c.R c.S c.N a m zero := by
  let b := atLength c (succ c.N)
  have hb : Γ ⊢[PRAAx] le one (succ c.N) := Common.one_le_succ c.N
  have pos := table_modulus_pos c
  let U := cubicIteration c.q c.F c.R c.S c.N a c.N
  let Tt := indeterminateJet c.q c.F c.R c.S (succ c.N)
  let A := formalMultiple c.q c.F c.R c.S c.N a m
  have hU0 : Γ ⊢[PRAAx] entry U zero ≐ coeffZero c.q c.F := cubic_iteration_initial _ _ _ _ _ _ _ pos
  have hA0 := point_x_initial c a m
  have B0 : Γ ⊢[PRAAx] formalMultiple c.q c.F c.R c.S c.N a zero ≐ pairT U Tt :=
    point_iteration_zero _ _ _ _ _ _ _ _
  have C0 : Γ ⊢[PRAAx] formalMultiple c.q c.F c.R c.S c.N a (succ (m + zero)) ≐
      addPair c.q c.F c.R c.S (succ c.N) a U Tt A :=
    (formal_multiple_congr _ _ _ _ _ _ (congrSucc (add_zero m))).eqTrans (formal_multiple_succ _ _ _ _ _ _ _)
  have sx : ofJet b (addX c.q c.F c.R c.S (succ c.N) a (fstT A) (sndT A)
      (fstT (formalMultiple c.q c.F c.R c.S c.N a zero)) (sndT (formalMultiple c.q c.F c.R c.S c.N a zero))) =
        ofJet b (addX c.q c.F c.R c.S (succ c.N) a (fstT A) (sndT A) U Tt) := by
    apply of_jet_congr
    ipra_rw [B0,fst_pair,snd_pair] using [subst_addX]
  have sy : ofJet b (addY c.q c.F c.R c.S (succ c.N) a (fstT A) (sndT A)
      (fstT (formalMultiple c.q c.F c.R c.S c.N a zero)) (sndT (formalMultiple c.q c.F c.R c.S c.N a zero))) =
        ofJet b (addY c.q c.F c.R c.S (succ c.N) a (fstT A) (sndT A) U Tt) := by
    apply of_jet_congr
    ipra_rw [B0,fst_pair,snd_pair] using [subst_addY]
  have cx : ofJet b (fstT (formalMultiple c.q c.F c.R c.S c.N a (succ (m + zero)))) =
      ofJet b (addX c.q c.F c.R c.S (succ c.N) a U Tt (fstT A) (sndT A)) :=
    of_jet_congr b ((congrFst C0).eqTrans (fst_pair _ _))
  have cy : ofJet b (sndT (formalMultiple c.q c.F c.R c.S c.N a (succ (m + zero)))) =
      ofJet b (addY c.q c.F c.R c.S (succ c.N) a U Tt (fstT A) (sndT A)) :=
    of_jet_congr b ((congrSnd C0).eqTrans (snd_pair _ _))
  have u := den_unit_of_initial b (fstT A) U hb hA0
  have l1 := cleared_addX b a (fstT A) (sndT A) U Tt hb hA0
  have l2 := cleared_addY b a (fstT A) (sndT A) U Tt hb hA0
  have r1 := cleared_addX b a U Tt (fstT A) (sndT A) hb hU0
  have r2 := cleared_addY b a U Tt (fstT A) (sndT A) hb hU0
  rw [Euler.den_comm, ← Euler.numX_comm] at r1
  rw [Euler.den_comm, ← Euler.numY_comm] at r2
  refine (near_iff b _ _ _ _).mpr ⟨?_, ?_⟩
  · rw [sx, cx]; exact cleared_unique u l1 r1
  · rw [sy, cy, cleared_unique u l2 r2, sub_self, MulZeroClass.mul_zero]

theorem additive_succ (c : TableContext Γ) (a h m k : PTm n) (hq : Γ ⊢[PRAAx] c.q ≐ succ (h + h))
    (hN : Γ ⊢[PRAAx] le one c.N) (ih : Γ ⊢[PRAAx] additiveFm c.q c.F c.R c.S c.N a m k) :
    Γ ⊢[PRAAx] additiveFm c.q c.F c.R c.S c.N a m (succ k) := by
  let b := atLength c (succ c.N)
  have hb : Γ ⊢[PRAAx] le one (succ c.N) := Common.one_le_succ c.N
  have pos := table_modulus_pos c
  let U := cubicIteration c.q c.F c.R c.S c.N a c.N
  let Tt := indeterminateJet c.q c.F c.R c.S (succ c.N)
  let A := formalMultiple c.q c.F c.R c.S c.N a m
  let B := formalMultiple c.q c.F c.R c.S c.N a k
  let C := formalMultiple c.q c.F c.R c.S c.N a (succ (m + k))
  let B' := formalMultiple c.q c.F c.R c.S c.N a (succ k)
  let C' := formalMultiple c.q c.F c.R c.S c.N a (succ (m + succ k))
  have hU0 : Γ ⊢[PRAAx] entry U zero ≐ coeffZero c.q c.F := cubic_iteration_initial _ _ _ _ _ _ _ pos
  have hA0 := point_x_initial c a m
  have hB0 := point_x_initial c a k
  obtain ⟨u₁, v, hu, eta, hv⟩ := formal_eta c a h hq hN
  have hP : ofJet b Tt ^ 2 + constant b a * ofJet b U * ofJet b Tt = ofJet b U + ofJet b U ^ 3 :=
    ordinary_cubic c a
  have hA : ofJet b (sndT A) ^ 2 + constant b a * ofJet b (fstT A) * ofJet b (sndT A) =
      ofJet b (fstT A) + ofJet b (fstT A) ^ 3 := point_curve c a m
  have hB : ofJet b (sndT B) ^ 2 + constant b a * ofJet b (fstT B) * ofJet b (sndT B) =
      ofJet b (fstT B) + ofJet b (fstT B) ^ 3 := point_curve c a k
  have fA := indeterminate_factor b (fstT A) hA0
  have fB := indeterminate_factor b (fstT B) hB0
  have hxA : ofJet b (fstT A) = ofJet b Tt * ofJet b (lowerJet (succ c.N) (fstT A)) := by
    rw [fA, _root_.mul_comm]
  have hxB : ofJet b (fstT B) = ofJet b Tt * ofJet b (lowerJet (succ c.N) (fstT B)) := by
    rw [fB, _root_.mul_comm]
  have hXS := cleared_addX b a (fstT A) (sndT A) (fstT B) (sndT B) hb hA0
  have hYS := cleared_addY b a (fstT A) (sndT A) (fstT B) (sndT B) hb hA0
  unfold additiveFm at ih
  obtain ⟨nearX, nearY⟩ := (near_iff b _ _ _ _).mp ih
  have eB' : Γ ⊢[PRAAx] B' ≐ addPair c.q c.F c.R c.S (succ c.N) a U Tt B := formal_multiple_succ _ _ _ _ _ _ _
  have bx : ofJet b (fstT B') = ofJet b (addX c.q c.F c.R c.S (succ c.N) a U Tt (fstT B) (sndT B)) :=
    of_jet_congr b ((congrFst eB').eqTrans (fst_pair _ _))
  have by' : ofJet b (sndT B') = ofJet b (addY c.q c.F c.R c.S (succ c.N) a U Tt (fstT B) (sndT B)) :=
    of_jet_congr b ((congrSnd eB').eqTrans (snd_pair _ _))
  have hXB' := cleared_addX b a U Tt (fstT B) (sndT B) hb hU0
  have hYB' := cleared_addY b a U Tt (fstT B) (sndT B) hb hU0
  rw [← bx] at hXB'
  rw [← by'] at hYB'
  have hXS' := cleared_addX b a (fstT A) (sndT A) (fstT B') (sndT B') hb hA0
  have hYS' := cleared_addY b a (fstT A) (sndT A) (fstT B') (sndT B') hb hA0
  have eC' : Γ ⊢[PRAAx] C' ≐ addPair c.q c.F c.R c.S (succ c.N) a U Tt C :=
    (formal_multiple_congr _ _ _ _ _ _ (congrSucc (add_succ m k))).eqTrans (formal_multiple_succ _ _ _ _ _ _ _)
  have cx : ofJet b (fstT C') = ofJet b (addX c.q c.F c.R c.S (succ c.N) a U Tt (fstT C) (sndT C)) :=
    of_jet_congr b ((congrFst eC').eqTrans (fst_pair _ _))
  have cy : ofJet b (sndT C') = ofJet b (addY c.q c.F c.R c.S (succ c.N) a U Tt (fstT C) (sndT C)) :=
    of_jet_congr b ((congrSnd eC').eqTrans (snd_pair _ _))
  have hXC' := cleared_addX b a U Tt (fstT C) (sndT C) hb hU0
  have hYC' := cleared_addY b a U Tt (fstT C) (sndT C) hb hU0
  rw [← cx] at hXC'
  rw [← cy] at hYC'
  have step := Euler.near_step (one_sub_indeterminate_unit b hb) (two_unit b h hq) hv hP hu
    (MulOneClass.mul_one _).symm eta hA hxA hB hxB hXS hYS nearX nearY hXB' hYB' hXS' hYS' hXC' hYC'
  unfold additiveFm
  exact (near_iff b _ _ _ _).mpr step

/-- `[m+1]P + [k+1]P` is near `[m+k+2]P` for every `k`. -/
theorem additive (c : TableContext Γ) (a h m k : PTm n) (hq : Γ ⊢[PRAAx] c.q ≐ succ (h + h))
    (hN : Γ ⊢[PRAAx] le one c.N) :
    Γ ⊢[PRAAx] additiveFm c.q c.F c.R c.S c.N a m k := by
  have base := additive_zero c a m
  ipra_induct k using [subst_additiveFm]
  · exact base
  · ipra_step [ih] with [base,hq,hN] using [subst_additiveFm]
    exact additive_succ (stepContext c _) (Syn.shift a) (Syn.shift h) (Syn.shift m) (var 0) hq hN ih

#print axioms near_iff
#print axioms additive_zero
#print axioms additive_succ
#print axioms additive

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

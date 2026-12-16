import IPRADerivations.Algebra.DividedPowers.KummerSquareModel
import IPRADerivations.Algebra.DividedPowers.ProjectedSpeedSquare

/-! # Height exactly two: the leading coefficient of multiplication by a prime

For the curve `y² + a x y = x + x³` over any packet of odd prime modulus `p`
and any parameter `a`, suppose the multiplication series of `p` vanishes
below `p²`. Then its coefficient `b` at `p²` satisfies `b² = 1`
(`prime_leading_square`). The Kummer ladder gives the first coordinate of the
`p`-th multiple as a quotient with numerator of degree `p²` and top
coefficient `1` (`square_rows_of_ladder`), and comparing leading terms gives
the square (`leading_square_of_rows`).

These are the statements of `KummerSquareModel.square_rows_model_of_ladder`
and `SepticSquareRows.septic_leading_square_rows_at`, which treat the algebra
of a fourth root of `63`; here the packet and the parameter are arbitrary and
the vanishing below `p²` is a hypothesis. With
`projected_prime_square_of_speed` it follows for every discriminant: if a
square root of `−δ` acts on the curve and `x² + δ` has no root modulo the odd
prime `p`, the reduced multiplication series of `p` vanishes below `p²` and
has a square root of one at `p²` (`speed_leading_square`). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Coefficients
open OrdinaryRing TableRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The degree-`p²` model in the packet `(p, F, R, 0)` for the parameter `a`, at length `D + 1`,
in the rows up to `2p²`. -/
def squareRowsFor (p F R a D Φ Ψ e : PTm n) : Fm PTm n :=
  let N := succ D
  let u := coeffUnit p F R zero
  let U := cubicIteration p F R zero D a D
  let X := fstT (pointIteration p F R zero N a U (indeterminateJet p F R zero N) (pred p))
  (jetAct p F R zero (succ D) u Φ ≐ Φ) ⋏ (entry Φ (p * p) ≐ u) ⋏ (entry Ψ zero ≐ u) ⋏
    sameThrough (jetMul p F R zero N X (jetMul p F R zero N (evalJet p F R zero e N U Ψ) (evalJet p F R zero e N U Ψ)))
      (evalJet p F R zero D N U Φ) (p * p + p * p)

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients TableRing
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The degree-`p²` model of an odd prime term `p` from the Kummer ladder, in any packet of modulus `p`. -/
theorem square_rows_of_ladder (p h F W a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] p ≐ succ (h + h))
    (hF : Γ ⊢[PRAAx] le one F) (hW : Γ ⊢[PRAAx] lt W (pw p F)) :
    let D := p * p + p * p + p + p
    let u := coeffUnit p F W zero
    let X := kummerLadder p F W zero (succ D) (jetConst p F (succ D) a) p p p
    let Xm := kummerLadder p F W zero (succ D) (jetConst p F (succ D) a) p p (pred p)
    Γ ⊢[PRAAx] Cleared.squareRowsFor p F W a D (jetAct p F W zero (succ D) u (sndT (fstT X)))
      (leadingJet p F W zero (succ D) (fstT (fstT Xm)) (sndT (fstT Xm)) (fstT (sndT Xm)) (sndT (sndT Xm))) D := by
  intro D u X Xm
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  let c : TableContext Γ := ⟨p, F, W, zero, D, h2, hF, hW⟩
  let b := atLength c (succ D)
  let A := jetConst p F (succ D) a
  let U := cubicIteration p F W zero D a D
  let Tt := indeterminateJet p F W zero (succ D)
  have hpD : Γ ⊢[PRAAx] le p D := le_add_left p _
  have hD2 : Γ ⊢[PRAAx] le two D := le_trans h2 hpD
  have hN : Γ ⊢[PRAAx] le two (succ D) := le_trans hD2 (le_succ_self D)
  have hpK := lt_pw_two_self (Γ := Γ) p
  have pp : Γ ⊢[PRAAx] succ (pred p) ≐ p := (prime_eq_succ_pred hp).eqSymm
  have q1one : Γ ⊢[PRAAx] one ≐ succ zero := .eqRefl _
  have quo1 : Γ ⊢[PRAAx] quo p one ≐ p :=
    (div_mod_unique_at (x := p) (d := one) (c := zero) (q := p) (r := zero) q1one (by ipra_ring) (le_refl one)).andE₁
  have mK : Γ ⊢[PRAAx] quo p (pw two (monus p p)) ≐ p :=
    (congrAp2 quoF (.eqRefl p) ((congrAp2 powF (monus_self p) (.eqRefl two)).eqTrans (pw_zero two))).eqTrans quo1
  have remp : Γ ⊢[PRAAx] rem p two ≐ one := (congrAp2 remF hodd (.eqRefl two)).eqTrans (rem_double_succ h)
  -- the last step is odd
  have dig : Γ ⊢[PRAAx] ladderDigit p p (pred p) ≐ one :=
    (congrAp2 remF ((congrAp2 quoF (.eqRefl p) ((congrAp2 powF ((congrMonus (.eqRefl p) pp).eqTrans (monus_self p))
      (.eqRefl two)).eqTrans (pw_zero two))).eqTrans quo1) (.eqRefl two)).eqTrans remp
  have e1 : Γ ⊢[PRAAx] X ≐ kummerLadder p F W zero (succ D) A p p (succ (pred p)) := by
    ipra_rw [pp] using [subst_kummerLadder]
  have eX : Γ ⊢[PRAAx] X ≐ pairT (oddPair p F W zero (succ D) (fstT Xm) (sndT Xm))
      (doublePair p F W zero (succ D) A (sndT Xm)) :=
    e1.eqTrans ((kummer_ladder_succ _ _ _ _ _ _ _ _ _).eqTrans (pick_one _ _ dig))
  have eF : Γ ⊢[PRAAx] fstT X ≐ oddPair p F W zero (succ D) (fstT Xm) (sndT Xm) := (congrFst eX).eqTrans (fst_pair _ _)
  let Ψ := leadingJet p F W zero (succ D) (fstT (fstT Xm)) (sndT (fstT Xm)) (fstT (sndT Xm)) (sndT (sndT Xm))
  have eB : Γ ⊢[PRAAx] fstT (fstT X) ≐ jetMul p F W zero (succ D) Ψ Ψ := (congrFst eF).eqTrans (fst_pair _ _)
  -- the range of the top invariant
  have four := Common.mul_le_mul h2 h2
  have range : Γ ⊢[PRAAx] lt (succ (succ (succ p * succ p))) (succ D) :=
    le_congr (by ipra_ring) (show Γ ⊢[PRAAx] succ (p * p + p + p + p * p) ≐ succ (p * p + p * p + p + p) by ipra_ring)
      (le_trans (Common.add_le_add (le_refl (p * p + p + p)) four) (le_succ_self (p * p + p + p + p * p)))
  -- tops
  have Tp := ladder_top p F W zero (succ D) a p p p h2 hF hW hN hpK (le_refl p) range
  unfold ladderTopFm at Tp
  have T0 := Tp.andE₁
  unfold topCutFm at T0
  have Vtop : Γ ⊢[PRAAx] entry (sndT (fstT X)) (p * p) ≐ u :=
    (entry_congr (.eqRefl _) (congrMul mK mK).eqSymm).eqTrans (T0.andE₂.andE₂.andE₂.eqTrans
      (pick_one _ _ ((congrAp2 remF mK (.eqRefl two)).eqTrans remp)))
  -- constants
  have lc := ladder_initial p F W zero (succ D) A p p (pred p) h2 hF hW hN
  unfold stateInitialFm at lc
  -- the evaluation invariant
  have low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) U one :=
    vanish_one_of_initial p F (succ D) (cubic_iteration_initial _ _ _ _ _ _ _ pos)
  have E := ladder_eval c a h p p p hodd hD2 hpK (le_refl p)
  unfold ladderEvalFm at E
  have inv := (pair_eval_iff c a _ _ _ low).mp E.andE₁
  unfold Cleared.squareRowsFor
  dsimp only
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · exact (of_jet_eq b).1 (of_jet_reduced b _)
  · have hpp : Γ ⊢[PRAAx] lt (p * p) (succ D) :=
      Common.lt_succ_of_le (le_trans (le_add_right (p * p) (p * p)) (le_trans (le_add_right _ p) (le_add_right _ p)))
    exact (jet_act_at p F W zero (succ D) u _ (p * p) hpp).eqTrans ((mul_pair_congr _ _ _ _ (.eqRefl u) Vtop).eqTrans
      (unit_square _ _ _ _ h2 hF hW))
  · exact leading_at_zero p F W zero (succ D) h2 hF hW hN lc.andE₁ lc.andE₂.andE₁ lc.andE₂.andE₂.andE₁
  · let Xp := fstT (pointIteration p F W zero (succ D) a U Tt (pred p))
    let EΨ := evalJet p F W zero D (succ D) U Ψ
    let LHS := jetMul p F W zero (succ D) Xp (jetMul p F W zero (succ D) EΨ EΨ)
    let RHS := evalJet p F W zero D (succ D) U (jetAct p F W zero (succ D) u (sndT (fstT X)))
    have predp : Γ ⊢[PRAAx] pred p ≐ succ (monus p two) :=
      (congrPred (prime_eq_succ_succ hp)).eqTrans (pred_succ _)
    have ox := multiple_x_origin c a (monus p two)
    dsimp only at ox
    have fixX := ox.1
    ipra_rw [predp.eqSymm] at fixX using [subst_jetAct,subst_coeffUnit,subst_pointIteration,
      subst_cubicIteration,subst_indeterminateJet]
    have fixL := jet_mul_fixed_left p F W zero (succ D) Xp (jetMul p F W zero (succ D) EΨ EΨ) h2 hF hW fixX
    have fixR := eval_jet_fixed p F W zero D (succ D) U (jetAct p F W zero (succ D) u (sndT (fstT X))) h2 hF hW
    have inv' : ofJet b (jetPower p F W zero (succ D) Tt (p + p)) *
        (evaluation c U low (ofJet b (sndT (fstT X))) -
          ofJet b (xOf p F W zero D a (quo p (pw two (monus p p)))) *
            evaluation c U low (ofJet b (fstT (fstT X)))) = 0 := inv
    have tpow : ofJet b (jetPower p F W zero (succ D) Tt (p + p)) =
        ofJet b (jetMonomial p F (succ D) (p + p) u) :=
      of_jet_congr b (indeterminate_power _ _ _ _ _ _ h2 hF hW)
    have xp : ofJet b (xOf p F W zero D a (quo p (pw two (monus p p)))) = ofJet b Xp :=
      of_jet_congr b ((xof_congr _ _ _ _ _ _ (mK.eqTrans pp.eqSymm)).eqTrans (xof_succ _ _ _ _ _ _ _))
    have evV : evaluation c U low (ofJet b (sndT (fstT X))) = ofJet b RHS :=
      (evaluation_jet c U low _).trans (of_jet_congr b (eval_reduced c U _).eqSymm)
    have evB : evaluation c U low (ofJet b (fstT (fstT X))) = ofJet b EΨ * ofJet b EΨ := by
      rw [of_jet_congr b eB, of_jet_mul, map_mul, evaluation_jet]
    have lhs : ofJet b LHS = ofJet b Xp * (ofJet b EΨ * ofJet b EΨ) := by rw [of_jet_mul, of_jet_mul]
    rw [tpow, xp, evV, evB] at inv'
    refine torsion_rows b LHS RHS (p + p) (p * p + p * p) fixL fixR ?_ ?_
    · rw [lhs]; linear_combination -inv'
    · exact lt_congr (show Γ ⊢[PRAAx] p * p + p * p + p + p ≐ (p * p + p * p) + (p + p) by ipra_ring)
        (.eqRefl _) (le_refl (succ D))


#print axioms square_rows_of_ladder

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open Primes (prime)
open Coefficients
open OrdinaryRing TableRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- `b² = 1` for the row `p²` of the multiplication series of `p`, given that the series vanishes
below `p²` and the degree-`p²` model in the rows up to `2p²`. -/
theorem leading_square_of_rows (p F W a D Φ Ψ e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) (hW : Γ ⊢[PRAAx] lt W (pw p F))
    (hDm : Γ ⊢[PRAAx] le (p * p + p * p) D)
    (hZ : Γ ⊢[PRAAx] jetVanish p F (succ D) (scalarAction p F W zero D a p) (p * p))
    (model : Γ ⊢[PRAAx] squareRowsFor p F W a D Φ Ψ e) :
    let u := coeffUnit p F W zero
    let b := entry (scalarAction p F W zero (p * p) a p) (p * p)
    Γ ⊢[PRAAx] coeffMul p F W zero u (coeffMul p F W zero b b) ≐ u := by
  intro u b
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  let m := p * p
  let d := D
  have hD : Γ ⊢[PRAAx] le one F := hF
  let c : TableContext Γ := ⟨p,F,W,zero,d,h2,hD,hW⟩
  have hm1 : Γ ⊢[PRAAx] le one m := Common.one_le_mul _ _ pos pos
  have hd : Γ ⊢[PRAAx] le one d := le_trans (le_trans hm1 (le_add_right m m)) hDm
  have h2m : Γ ⊢[PRAAx] lt (m + m) (succ d) := Common.lt_succ_of_le hDm
  have hmd : Γ ⊢[PRAAx] le m d := le_trans (le_add_right m m) hDm
  have h2N : Γ ⊢[PRAAx] lt two (succ d) :=
    Common.lt_succ_of_le (le_trans (le_congr (by ipra_ring) (.eqRefl _) (add_le_add₂ hm1 hm1)) hDm)
  -- the index of `[p]` and of `[succ (monus p 2)]`
  have predp : Γ ⊢[PRAAx] pred p ≐ succ (monus p two) :=
    (congrPred (prime_eq_succ_succ hp)).eqTrans (pred_succ _)
  have curve := (multiple_motion c a (pred p)).andE₁
  have ox := multiple_x_origin c a (monus p two)
  dsimp only at ox
  have fixX := ox.1
  have X0 := ox.2
  ipra_rw [predp.eqSymm] at fixX using [subst_jetAct,subst_coeffUnit,subst_pointIteration,
    subst_cubicIteration,subst_indeterminateJet]
  ipra_rw [predp.eqSymm] at X0 using [LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,
    subst_pointIteration,subst_cubicIteration,subst_indeterminateJet,subst_coeffZero]
  have lowU := cubic_iteration_order p F W zero d a d pos
  have leadU := formal_x_lead c a h2N
  unfold squareRowsFor at model
  have long := square_leading_of_rows_at p F W zero (succ d) (jetConst p F (succ d) a) _ _ _ Φ Ψ m e d
    h2 hD hW curve fixX X0 hZ hm1 h2m lowU leadU hmd model.andE₁ model.andE₂.andE₁ model.andE₂.andE₂.andE₁
    model.andE₂.andE₂.andE₂
  have same := same_through_at (scalar_action_prefix c a p m hmd) (le_refl m)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (mul_pair_congr _ _ _ _ same.eqSymm same.eqSymm)).eqTrans long


/-- Vanishing below `p²` gives `b² = 1`, in any packet of odd prime modulus. -/
theorem prime_leading_square (p h F W a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] p ≐ succ (h + h))
    (hF : Γ ⊢[PRAAx] le one F) (hW : Γ ⊢[PRAAx] lt W (pw p F))
    (hZ : let D := p * p + p * p + p + p
      Γ ⊢[PRAAx] jetVanish p F (succ D) (scalarAction p F W zero D a p) (p * p)) :
    let u := coeffUnit p F W zero
    let b := entry (scalarAction p F W zero (p * p) a p) (p * p)
    Γ ⊢[PRAAx] coeffMul p F W zero u (coeffMul p F W zero b b) ≐ u := by
  have model := square_rows_of_ladder p h F W a hp hodd hF hW
  have hDm : Γ ⊢[PRAAx] le (p * p + p * p) (p * p + p * p + p + p) :=
    le_trans (le_add_right _ p) (le_add_right _ p)
  exact leading_square_of_rows p F W a _ _ _ _ hp hF hW hDm hZ model

variable [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

/-- From an action of `√−δ` at an odd prime where `x² + δ` has no root: the multiplication series
of `p`, reduced modulo `p`, vanishes below `p²` and its coefficient at `p²` squares to one. -/
theorem speed_leading_square (p k D R S a δ α g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hpar : Γ ⊢[PRAAx] par p ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hdk : Γ ⊢[PRAAx] lt (p * p + p * p + p + p) k)
    (αfixk : Γ ⊢[PRAAx] coeffMul (pw p k) D R S (coeffUnit (pw p k) D R S) α ≐ α)
    (sq : Γ ⊢[PRAAx] coeffMul (pw p k) D R S α α ≐
      coeffScale (pw p k) D (pred (pw p k)) (coeffScalar (pw p k) D R S δ))
    (real : let d := p * p + p * p + p + p
      Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) α (translatedCoordinate p k D R S d a) ≐
        evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g) :
    let d := p * p + p * p + p + p
    let U := residueRelation (pw p k) p D R
    let A := inst2 projectBody a (pairT p D)
    let u := coeffUnit p D U zero
    let b := entry (scalarAction p D U zero (p * p) A p) (p * p)
    Γ ⊢[PRAAx] jetVanish p D (succ d) (scalarAction p D U zero d A p) (p * p) ⋏
      coeffMul p D U zero u (coeffMul p D U zero b b) ≐ u := by
  intro d U A u b
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hpd : Γ ⊢[PRAAx] le (p * p) d :=
    le_trans (le_add_right (p * p) (p * p)) (le_trans (le_add_right _ p) (le_add_right _ p))
  have hd : Γ ⊢[PRAAx] le one d := le_trans (Common.one_le_mul _ _ pos pos) hpd
  have size : Γ ⊢[PRAAx] le (p * p) (succ d) := le_trans hpd (le_succ_self d)
  have hZ := projected_prime_square_of_speed p k D R S d a δ α g hp hpar big miss hk hd hdk hD hR
    αfixk sq real size
  have hu : Γ ⊢[PRAAx] lt U (pw p D) := residue_relation_lt (pw p k) p D R pos
  have hodd : Γ ⊢[PRAAx] p ≐ succ (half p + half p) := (odd_of hpar).eqTrans (by ipra_ring)
  exact .andI hZ (prime_leading_square p (half p) D U A hp hodd hD hu hZ)

#print axioms leading_square_of_rows
#print axioms prime_leading_square
#print axioms speed_leading_square

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared

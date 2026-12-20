import IPRADerivations.Algebra.DividedPowers.KummerLadderStep
import IPRADerivations.Algebra.DividedPowers.KummerLadderTopStep
import IPRADerivations.Algebra.DividedPowers.TorsionRows
import IPRADerivations.Algebra.DividedPowers.SepticQuarticModel
import IPRADerivations.DiophantineNumberTheory.FermatTwoSquares

/-! # The degree-`p²` model from the Kummer ladder

In any packet of modulus an odd prime `p`, take `p` steps of the
Kummer ladder at length `D + 1`, where `D = 2p² + 2p`. The numerator
`Φ` is the reduced numerator of the multiple and `Ψ` is the leading
jet of the last odd step. The ladder identity holds after multiplication
by `T^(2p)`, giving agreement through row `2p²` by `torsion_rows`.
The two coefficient conditions follow from `ladder_top` and
`ladder_initial`.

Specializing `square_rows_of_ladder` to the algebra of `x⁴ = 63` gives
`square_rows_model_of_ladder` and the quartic action. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] {n : ℕ}

/-- Use all `D + 1` coefficients of the numerator at precision `D + 1`. -/
def squareRowsFor (p F R a D Φ Ψ e : PTm n) : Fm PTm n :=
  squareRowsAtDegree p F R a D D Φ Ψ e

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients TableRing
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)

section Powers
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lt_pw_two_step {x : PTm n} (ih : Γ ⊢[PRAAx] lt x (pw two x)) : Γ ⊢[PRAAx] lt (succ x) (pw two (succ x)) := by
  have one_le : Γ ⊢[PRAAx] le one (pw two x) := pw_one_le Common.one_le_two _
  have s : Γ ⊢[PRAAx] le (succ x + one) (pw two x + pw two x) := Common.add_le_add ih one_le
  exact lt_congr (.eqRefl _) ((pw_succ two x).eqTrans (by ipra_ring)).eqSymm (le_congr (by ipra_ring) (.eqRefl _) s)

theorem lt_pw_two_self (x : PTm n) : Γ ⊢[PRAAx] lt x (pw two x) := by
  ipra_induct x using [pw]
  · exact lt_congr (.eqRefl _) (pw_zero two).eqSymm (le_refl one)
  · ipra_step [ih] using [pw]
    exact lt_pw_two_step ih

end Powers

section Ladder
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
  dsimp only [Cleared.squareRowsFor, Cleared.squareRowsAtDegree]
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

end Ladder

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

section Model
variable [ModularCoefficients]

/-- The degree-`p²` model of an odd prime term `p`, from the Kummer ladder. -/
theorem square_rows_model_of_ladder (p h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hodd : Γ ⊢[PRAAx] p ≐ succ (h + h)) :
    let F : PTm n := num 4
    let W := weightedRoot p (num 63) one
    let D := p * p + p * p + p + p
    let a := basis p F one
    let u := coeffUnit p F W zero
    let X := kummerLadder p F W zero (succ D) (jetConst p F (succ D) a) p p p
    let Xm := kummerLadder p F W zero (succ D) (jetConst p F (succ D) a) p p (pred p)
    Γ ⊢[PRAAx] Cleared.squareRowsModelAt p D (jetAct p F W zero (succ D) u (sndT (fstT X)))
      (leadingJet p F W zero (succ D) (fstT (fstT Xm)) (sndT (fstT Xm)) (fstT (sndT Xm)) (sndT (sndT Xm))) D := by
  intro F W D a u X Xm
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hF : Γ ⊢[PRAAx] le one F := num_le (a := 1) (b := 4) (by decide)
  have hW : Γ ⊢[PRAAx] lt W (pw p F) := weighted_root_lt p (num 63) F one pos hF
  exact square_rows_of_ladder p h F W a hp hodd hF hW

end Model

section Quartic
variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]
open LeanProofs.IPRA.Algebra.PolynomialWords (septicSquareClass septic_square_conditions_at)

/-- The quartic action at every prime term `p ≡ 5, 13, 17 (mod 28)`. -/
theorem quartic_action_of_prime (p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) : Cleared.QuarticAction Γ p := by
  have mod4 := (septic_square_conditions_at hp residue).andE₁
  have e4 : Γ ⊢[PRAAx] two * two ≐ num 4 := by ipra_ring
  have hpar : Γ ⊢[PRAAx] par p ≐ one :=
    (LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares.mod4_parities
      ((congrAp2 remF (.eqRefl p) e4).eqTrans mod4)).andE₁
  have hodd : Γ ⊢[PRAAx] p ≐ succ (half p + half p) :=
    (odd_of hpar).eqTrans (by ipra_ring)
  have model := square_rows_model_of_ladder p (half p) hp hodd
  have hDm : Γ ⊢[PRAAx] le (p * p + p * p) (p * p + p * p + p + p) :=
    le_trans (le_add_right _ p) (le_add_right _ p)
  exact Cleared.quartic_action_of_rows_model_at p _ _ _ _ hp residue hDm model

/-- `QuarticPrime` from primality and the residue class alone. -/
theorem quartic_prime_of_class {Ω : Set (Fm PTm n)} {p : PTm n}
    (h : (prime p ⋏ septicSquareClass p) ∈ Ω) : Cleared.QuarticPrime Ω p :=
  ⟨_, h, fun _ t => ⟨t.andE₁, t.andE₂, quartic_action_of_prime p t.andE₁ t.andE₂⟩⟩

end Quartic

#print axioms square_rows_of_ladder
#print axioms square_rows_model_of_ladder
#print axioms quartic_action_of_prime
#print axioms quartic_prime_of_class
#print axioms lt_pw_two_self

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

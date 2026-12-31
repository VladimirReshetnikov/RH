import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.BinaryPhase
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxUnitaryDigit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumUnitaryPhase

/-! # The ordinary binary sign as a finite trace character

At an occupied pair the translated numerator has residue D times
the table bit modulo 2D, where D includes both the discriminant
and the squared denominator. For either sign of the numerator,
the root sample converges to the rational sign used by the table. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (integralA integralB digitModulus translatedOperator translatedArgs translatedUnitary
    positiveBlocks positiveArgs movedTrace traceDenominator unitary_exact)
open LeanProofs.IPRA.Analysis.GaussianBinaryAverage (binaryReadback binary_readback)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (binary_phase remainder)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open CharacterHalfTurnReadback (halfTurnClock)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive conductor_dvd)
open TerminalVacuumNegativeNorm (sixth two_dvd_parameter three_dvd_parameter six_times sixth_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitaryCharacterLaw (f g : PTm 2) (X Y : QBody) (U V a b y B s i t j L H x p n₀ : PTm n) :=
  let P := conductor a b
  let k := a+b+num 3
  let T : PTm n := num 2310
  let K := digitModulus P (L*H) two
  let u := translatedArgs T P U V (sixth a b) K x
  let D := traceDenominator (num 9239) (L*H) P
  let z := movedTrace (translatedOperator f g X Y) positiveBlocks integralA integralB
    (U*V*phi P) (U*V) (phi P) T u (positiveArgs P) (point (U*V) P y k s i) (point (U*V) P y k t j)
  let bit := tableBit (U*V) P y k B s i t j
  occupied (U*V) P y k s i ⋏ occupied (U*V) P y k t j ⟶
    translatedUnitary X Y T P U V (sixth a b) L H K x ⟶
    (lt bit two ⋏ remainder (-z) (D*two) ≐ D*bit ⋏ remainder z (D*two) ≐ D*bit) ⋏
      (le (halfTurnClock (D*two) n₀) p ⟶ binaryReadback p D bit n₀ z)

theorem unitary_character (f g : PTm 2) (X Y : QBody)
    (U V a b y B s i t j L H x p n₀ : PTm n)
    (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] unitaryCharacterLaw f g X Y U V a b y B s i t j L H x p n₀ := by
  let P := conductor a b
  let T : PTm n := num 2310
  let d : PTm n := num 9239
  let k := a+b+num 3
  let D := traceDenominator d (L*H) P
  have h := unitary_table f g X Y U V a b y B s i t j L H x hl hh
  have hd : Γ ⊢[PRAAx] le one d := num_le (a := 1) (b := 9239) (by decide)
  have hp := conductor_positive (Γ := Γ) a b
  have hd' := Common.one_le_mul _ _ (Common.one_le_mul L H hl hh) hp
  have pos : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hd (Common.one_le_mul _ _ hd' hd')
  have disc : Γ ⊢[PRAAx] two*two*num 2310 ≐ num 9239+one := by ipra_ring
  unfold unitaryCharacterLaw
  ipra_enter [hpair,hunit]
  have bit := (Prf.impE (Prf.impE h.wk2 hpair) hunit).eqSymm
  have e := exact_on_points (U*V) P y k s i t j hp.wk2 (conductor_dvd a b)
    hpair.andE₁ hpair.andE₂
  have r := unitary_exact f g X Y integralA integralB T P U V (sixth a b) L H x _ _ d two
    two_dvd_parameter three_dvd_parameter hp.wk2 (six_times a b) (sixth_lt a b) hl.wk2 hh.wk2
    Common.one_le_two disc.wk2 hd.wk2 hunit e
  exact .andI (binary_phase D _ _ pos.wk2 r bit)
    (.impI (binary_readback p D _ n₀ _ pos.wk2.wk r.wk bit.wk .hyp0))

theorem unitary_character_closed (f g : PTm 2) (X Y : QBody) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 15
      (unitaryCharacterLaw f g X Y (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
        (var 6) (var 7) (var 8) (var 9) (succ (var 10)) (succ (var 11))
        (var 12) (var 13) (var 14)) :=
  closeUniv 15 (unitary_character f g X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Common.one_le_succ _) (Common.one_le_succ _))

#print axioms unitary_character
#print axioms unitary_character_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

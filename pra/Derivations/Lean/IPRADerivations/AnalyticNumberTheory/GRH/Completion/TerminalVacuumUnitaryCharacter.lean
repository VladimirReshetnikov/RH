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
    positiveBlocks positiveArgs movedTrace traceDenominator moved_trace_exact signedGram
    translatedFrame translated_gram translated_adjoints)
open LeanProofs.IPRA.QBody (slotSigns slot_unit_weights)
open LeanProofs.IPRA.Analysis.GaussianBinaryAverage (binaryReadback binary_readback)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (binary_phase remainder)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open CharacterHalfTurnReadback (halfTurnClock)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive conductor_dvd)
open TerminalVacuumNegativeNorm (sixth two_dvd_parameter three_dvd_parameter six_times sixth_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def movedCharacter (A G : QBody) (M L P C u g y k B s i t j p n₀ : PTm n) :=
  let D := traceDenominator (num 9239) C P
  let z := movedTrace A G integralA integralB M L (phi P) (num 2310) u g
    (point L P y k s i) (point L P y k t j)
  let bit := tableBit L P y k B s i t j
  (lt bit two ⋏ remainder (-z) (D*two) ≐ D*bit ⋏ remainder z (D*two) ≐ D*bit) ⋏
    (le (halfTurnClock (D*two) n₀) p ⟶ binaryReadback p D bit n₀ z)

theorem character_of_gram (A G : QBody) (w : ZB) (M L P C u g z y k B s i t j p n₀ : PTm n)
    (hc : Γ ⊢[PRAAx] le one C) (hp : Γ ⊢[PRAAx] le one P)
    (hP : Γ ⊢[PRAAx] dvd P (pw (num 2310) k))
    (hpair : Γ ⊢[PRAAx] occupied L P y k s i ⋏ occupied L P y k t j)
    (hw : Γ ⊢[PRAAx] ZB.unitWeights w L z two)
    (gram : Γ ⊢[PRAAx] signedGram A G w M L (phi P) P (num 2310) C u g z two) :
    Γ ⊢[PRAAx] movedCharacter A G M L P C u g y k B s i t j p n₀ := by
  let d : PTm n := num 9239
  let D := traceDenominator d C P
  have hd : Γ ⊢[PRAAx] le one d := num_le (a := 1) (b := 9239) (by decide)
  have hcp := Common.one_le_mul C P hc hp
  have pos : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hd (Common.one_le_mul _ _ hcp hcp)
  have disc : Γ ⊢[PRAAx] two*two*num 2310 ≐ num 9239+one := by ipra_ring
  have h := moved_table A G w M C u g L P y k B s i t j z hc hp hP
  have bit := (((h.impE hpair).impE hw).impE gram).eqSymm
  have e := exact_on_points L P y k s i t j hp hP hpair.andE₁ hpair.andE₂
  have r := moved_trace_exact A G integralA integralB w M L (phi P) P _ d C u g _ _ z two
    disc hd hc hp Common.one_le_two gram e
  exact .andI (binary_phase D _ _ pos r bit)
    (.impI (binary_readback p D _ n₀ _ pos.wk r.wk bit.wk .hyp0))

def unitaryCharacterLaw (f g : PTm 2) (X Y : QBody) (U V a b y B s i t j L H x p n₀ : PTm n) :=
  let P := conductor a b
  let k := a+b+num 3
  let T : PTm n := num 2310
  let K := digitModulus P (L*H) two
  let u := translatedArgs T P U V (sixth a b) K x
  occupied (U*V) P y k s i ⋏ occupied (U*V) P y k t j ⟶
    translatedUnitary X Y T P U V (sixth a b) L H K x ⟶
    movedCharacter (translatedOperator f g X Y) positiveBlocks (U*V*phi P) (U*V) P (L*H)
      u (positiveArgs P) y k B s i t j p n₀

theorem unitary_character (f g : PTm 2) (X Y : QBody)
    (U V a b y B s i t j L H x p n₀ : PTm n)
    (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] unitaryCharacterLaw f g X Y U V a b y B s i t j L H x p n₀ := by
  let P := conductor a b
  let T : PTm n := num 2310
  let K := digitModulus P (L*H) two
  let v := translatedFrame T P U V (sixth a b) K x
  have hp := conductor_positive (Γ := Γ) a b
  unfold unitaryCharacterLaw
  ipra_enter [hpair,hunit]
  have gram := translated_gram f g X Y positiveBlocks (slotSigns f g) T P U V (sixth a b) L H x
    (positiveArgs P) (pairT V v) two two_dvd_parameter three_dvd_parameter hp.wk2 (six_times a b)
    (sixth_lt a b) hl.wk2 hh.wk2 Common.one_le_two hunit
    (translated_adjoints f g X Y T P U V (sixth a b) K x hp.wk2)
  exact character_of_gram _ _ _ _ _ P _ _ _ _ y _ B s i t j p n₀ (Common.one_le_mul L H hl.wk2 hh.wk2)
    hp.wk2 (conductor_dvd a b) hpair (slot_unit_weights f g U V v) gram

theorem unitary_character_closed (f g : PTm 2) (X Y : QBody) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 15
      (unitaryCharacterLaw f g X Y (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
        (var 6) (var 7) (var 8) (var 9) (succ (var 10)) (succ (var 11))
        (var 12) (var 13) (var 14)) :=
  closeUniv 15 (unitary_character f g X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Common.one_le_succ _) (Common.one_le_succ _))

#print axioms character_of_gram
#print axioms unitary_character
#print axioms unitary_character_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

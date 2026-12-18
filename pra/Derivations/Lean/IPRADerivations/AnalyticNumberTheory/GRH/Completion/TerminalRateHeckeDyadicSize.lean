import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDyadicComparison
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.HarmonicJetBits

/-! # Reserve the norm size before choosing the harmonic mesh

The exact numerator uses the mesh. Its size bound uses only lift
lengths and binary lengths. Multiplying by the three copies of the
level factor gives the envelope needed by the indexed mesh proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.FlatRows

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.BinaryRatio (powerDigits power_le)
open FinalLevelPlaceCount (fullCount)
open HarmonicJetBits (bits pair_price)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Scale atIndex at_index indexed)

variable {Γ : List (Fm PTm 1)}

def maxDigits (u f b w r : PTm 1) :=
  let j := succ (fstT (var 0 : PTm 1))
  let a := lengthAt b j r (clamped r)
  let d := lengthAt w j r (clamped r)
  two*(u*bits (num 30) b a + monus f u*bits (num 30) b d + num 4)

theorem cost_le (u f b w r Y M L E V : PTm 1)
    (ht : Γ ⊢[PRAAx] le one (Y*E*fact L))
    (hv : Γ ⊢[PRAAx] le V (num 30*E*logNum M (fact L) b)) :
    let T := Y*E*fact L
    Γ ⊢[PRAAx] le (powerDigits T (liftExponent T u f b w r Y M L E V)) (maxDigits u f b w r) := by
  intro T
  let j := succ (fstT (var 0 : PTm 1))
  let z := clamped r
  let a := lengthAt b j r z
  let d := lengthAt w j r z
  let J := jetPrice u f b w j r z M L E V
  have sum : Γ ⊢[PRAAx] le J (E*fact L*(u*bits (num 30) b a + monus f u*bits (num 30) b d)) :=
    pair_price u (monus f u) a d hv
  apply power_le ht
  have cut := Common.monus_le_self (Γ := Γ) (Y*J+num 4) (num 8*f*T)
  change Γ ⊢[PRAAx] le (two*monus (Y*J+num 4) (num 8*f*T))
    (T*(two*(u*bits (num 30) b a + monus f u*bits (num 30) b d + num 4)))
  unfold T
  ipra_le 𝔞 two*sl cut + 𝔞 (two*Y)*sl sum + 𝔞 (two*num 4)*sl ht

variable (s : Inputs) (x q p u b w : PTm 1)

def digitLimit := maxDigits (atIndex u) (atIndex (fullCount s.leftModulus x))
  (atIndex b) (atIndex w) (atIndex (auxiliaryRank x))

def sizeLimit :=
  let H := atIndex (levelFactor s x q p)
  H*one*H*(H*pw two (atIndex (digitLimit s x u b w)))

theorem digits_le (m : PTm 1) (S : Scale) (Y M L V E : PTm 1)
    (hu : S.U = Y*E) (hf : S.F = fact L) (ht : Γ ⊢[PRAAx] le one (S.U*S.F))
    (hv : Γ ⊢[PRAAx] le V (num 30*E*logNum M (fact L) b)) :
    indexed Γ m ⊢[PRAAx] le (jetDigits s x S u b w Y M L V E) (digitLimit s x u b w) := by
  have pos : indexed Γ m ⊢[PRAAx] le one (atIndex Y*atIndex E*fact (atIndex L)) := by
    rw [hu,hf] at ht
    simpa only [atIndex,scalarAt,subst_le,PTm.subst_mul,fact,subst_ap2,one,PTm.subst_succ,
      PTm.subst_zero] using at_index m ht
  have cap : indexed Γ m ⊢[PRAAx] le (atIndex V) (num 30*atIndex E*logNum (atIndex M)
      (fact (atIndex L)) (atIndex b)) := by
    simpa only [atIndex,scalarAt,subst_le,PTm.subst_mul,PTm.subst_num,logNum,Harmonic.S,
      fact,subst_ap2,PTm.subst_zero,PTm.subst_monus] using at_index m hv
  have a : S.index.U*S.index.F = atIndex Y*atIndex E*fact (atIndex L) := by
    simp only [Scale.index,hu,hf,atIndex,scalarAt,PTm.subst_mul,fact,subst_ap2,PTm.subst_zero]
  unfold jetDigits
  rw [a]
  exact cost_le _ _ _ _ _ _ _ _ _ _ pos cap

theorem size_le (S : Scale) (Y M L V E : PTm 1)
    (hq : Γ ⊢[PRAAx] le two (idx q)) (hp : Γ ⊢[PRAAx] le two (idx p))
    (hk : Γ ⊢[PRAAx] le (atIndex (jetDigits s x S u b w Y M L V E))
      (atIndex (digitLimit s x u b w))) :
    let A := (dyadicRows s x q p S u b w Y M L V E).input s x q p b w S.c
    Γ ⊢[PRAAx] le (A.size (A.flat s x q p)) (sizeLimit s x q p u b w) := by
  intro A
  let H := atIndex (levelFactor s x q p)
  have eq : A.emptyDen = H := (level_at s x q p).symm
  have e : A.flat s x q p = H := eq
  have small : Γ ⊢[PRAAx] le A.mainNum (pw two (atIndex (digitLimit s x u b w))) :=
    le_congr (at_power _).eqSymm (.eqRefl _) (pw_le_pw_exp Common.one_le_two hk)
  have den : Γ ⊢[PRAAx] A.mainDen ≐ H := at_denominator _ (level_positive s x q p hq hp)
  unfold NormInput.size
  rw [eq,e]
  exact Common.mul_le_mul (le_congr (congrMul (.eqRefl _) den.eqSymm) (.eqRefl _) (le_refl _))
    (mul_le_mul_left H small)

#print axioms cost_le
#print axioms digits_le
#print axioms size_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.FlatRows

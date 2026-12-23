import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonicFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchScaledJet

/-! # A reciprocal logarithmic bound for the two jet weights

The factorials, level primes, discriminant and lower period denominator
all occur reciprocally. Each of their harmonic logarithms therefore
has the correct sign without an endpoint correction. Only the period
numerator contributes a mesh error. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetReciprocal

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open RationalLogarithmRate (under under_congr under_nat_harmonic under_reciprocal_harmonic
  change_scale power product)
open TerminalGainArchScaledJet (jet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetProduct (b w u v E I D Q : PTm n) :=
  let S := u*b+v*w
  pw (pw (fact b) u*pw (fact w) v) E*pw (I*Q) (E*S)*pw D S

def jetPrice (M F E cp cn S J : PTm n) :=
  ZT.ofNat M*(ZT.ofNat (E*S)*(ZT.ofNat (F+cp)-ZT.ofNat cn)-ZT.ofNat J)+ZT.ofNat (E*S*F)

/-- `V` is the paid period numerator. The bound retains the original
center and the two original jet counts at the common mesh. -/
theorem under_jet (b w u v E I D P Q M L cp cn V : PTm n)
    (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] le one I) (hd : Γ ⊢[PRAAx] le one D)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (fb : Γ ⊢[PRAAx] le (M*succ (fact b)) L) (fw : Γ ⊢[PRAAx] le (M*succ (fact w)) L)
    (fi : Γ ⊢[PRAAx] le (M*succ I) L) (fd : Γ ⊢[PRAAx] le (M*succ D) L)
    (fp : Γ ⊢[PRAAx] le (M*succ P) L) (fq : Γ ⊢[PRAAx] le (M*succ Q) L)
    (paid : Γ ⊢[PRAAx] E*cn+E*logNum M (fact L) P+V ≐
      E*(fact L+cp)+(E*(logNum M (fact L) I+logNum M (fact L) Q)+logNum M (fact L) D)) :
    let S := u*b+v*w
    let J := u*jet M L E V b+v*jet M L E V w
    Γ ⊢[PRAAx] under (pw P (E*S)) (jetProduct b w u v E I D Q) (M*fact L)
      (jetPrice M (fact L) E cp cn S J) := by
  intro S J
  have hf := factorial_positive (Γ := Γ) L
  have ht := Common.one_le_mul _ _ hm hf
  have lower (a : PTm n) (ha : Γ ⊢[PRAAx] le one a) (fit : Γ ⊢[PRAAx] le (M*succ a) L) :
      Γ ⊢[PRAAx] under one a (M*fact L) (-ZT.ofNat (M*logNum M (fact L) a)) :=
    change_scale hf ht (under_reciprocal_harmonic ha hm fit) (by ipra_lc [logNum])
  have upper : Γ ⊢[PRAAx] under P one (M*fact L) (ZT.ofNat (M*logNum M (fact L) P+fact L)) :=
    under_nat_harmonic hp hm fp
  have rows := product ht (power u ht (lower _ (factorial_positive b) fb))
    (power v ht (lower _ (factorial_positive w) fw))
  have level := product ht (lower I hi fi) (lower Q hq fq)
  have den := product ht (product ht (power E ht rows) (power (E*S) ht level))
    (power S ht (lower D hd fd))
  have units : Γ ⊢[PRAAx] pw (pw one u*pw one v) E*pw (one*one) (E*S)*pw one S ≐ one := by
    have row := (congrMul (pw_base_one (Γ := Γ) u) (pw_base_one v)).eqTrans (one_mul _)
    have r := (congrAp2 powF (.eqRefl E) row).eqTrans (pw_base_one E)
    have l := (congrAp2 (Γ := Γ) powF (.eqRefl (E*S)) (one_mul one)).eqTrans (pw_base_one _)
    exact (congrMul ((congrMul r l).eqTrans (one_mul _)) (pw_base_one S)).eqTrans (one_mul _)
  refine under_congr ht ((congrMul (.eqRefl _) units).eqTrans (Common.mul_one_right _))
    ((congrMul (pw_base_one _) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _) ?_
    (product ht (power (E*S) ht upper) den)
  ipra_lc [jetPrice,J,jet,S] 𝔞 (M*S)*natEq paid

#print axioms under_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetReciprocal

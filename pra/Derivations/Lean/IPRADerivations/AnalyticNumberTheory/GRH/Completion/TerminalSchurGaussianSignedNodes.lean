import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianSignedGrid
import IPRADerivations.Foundations.BackwardViability
import IPRADerivations.Core.InductTactics

/-! Decode a signed grid word into complex coordinates with one shared
denominator. The exact sum of their squared moduli is the radial parameter
of the product of the axis Gaussians. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedNodes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open ComplexLogarithmRemainder (code normSq normSq_code)
open GaussianRationalHorner (ofGaussian ofGaussian_represents scalar_congr)
open GaussianRationalMetric (qnormSq qnormSq_represents)
open TerminalSchurGaussianSignedGrid (panel sign address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (M w a C : PTm n) := pairT M (pairT w (pairT a C))
def step (z : PTm n) := fstT z
def word (z : PTm n) := fstT (sndT z)
def left (z : PTm n) := fstT (sndT (sndT z))
def span (z : PTm n) := sndT (sndT (sndT z))
def addressAt (i z : PTm n) := digit (two*step z) (word z) i
def numerator (i z : PTm n) := left z*step z+span z*panel (step z) (addressAt i z)
def denominator (E z : PTm n) := E*step z
def signAt (i z : PTm n) := sign (step z) (addressAt i z)
def signedNumerator (i z : PTm n) : ZT n :=
  ZT.ofNat (numerator i z) - ZT.ofNat (two*numerator i z*signAt i z)

def coordinateCode (i z : PTm n) :=
  code (signedNumerator (two*i) z) (signedNumerator (succ (two*i)) z)
def coordinate (i E z : PTm n) := ofGaussian (coordinateCode i z) (denominator E z)

def axisSquare (i z : PTm n) := numerator i z*numerator i z
def complexSquare (i z : PTm n) := axisSquare (two*i) z+axisSquare (succ (two*i)) z
def axisSquareBody : PTm 2 := axisSquare (var 0) (var 1)
def complexSquareBody : PTm 2 := complexSquare (var 0) (var 1)

ipra_subst data
ipra_subst step
ipra_subst word
ipra_subst left
ipra_subst span
ipra_subst addressAt [two]
ipra_subst numerator
ipra_subst denominator
ipra_subst signAt
ipra_subst axisSquare
ipra_subst complexSquare [two]

theorem step_at (M w a C : PTm n) : Γ ⊢[PRAAx] step (data M w a C) ≐ M := fst_pair _ _

/-- The word address is within the signed axis even when the dimension
is larger than the number of panels. -/
theorem sign_bit (i z : PTm n) (h : Γ ⊢[PRAAx] le one (step z)) :
    Γ ⊢[PRAAx] signAt i z ≐ zero ⋎ signAt i z ≐ one := by
  have m := Common.one_le_mul two (step z) (le_succ_self one) h
  have small : Γ ⊢[PRAAx] lt (addressAt i z) (two*step z) :=
    (div_mod_at (x := quo (word z) (pw (two*step z) i)) (Common.pos_of_one_le m)).andE₂
  exact bit_of_lt_two (address (step z) (addressAt i z) h small).andE₂.andE₁

private theorem signed_square (i z : PTm n) (h : Γ ⊢[PRAAx] le one (step z)) :
    Γ ⊢[PRAAx] ZT.eq (signedNumerator i z*signedNumerator i z) (ZT.ofNat (axisSquare i z)) := by
  have s := sign_bit i z h
  refine .orE s ?_ ?_
  · have eq := natEq (Prf.hyp0 :
      (signAt i z ≐ zero) :: Γ ⊢[PRAAx] signAt i z ≐ zero)
    apply ZT.derive
    simp only [signedNumerator,axisSquare,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_ofNat,Q.mk_mul,map_mul,eq]
    ipra_simps
    ring
  · have eq := natEq (Prf.hyp0 :
      (signAt i z ≐ one) :: Γ ⊢[PRAAx] signAt i z ≐ one)
    apply ZT.derive
    simp only [signedNumerator,axisSquare,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_ofNat,Q.mk_mul,map_mul,eq]
    ipra_simps
    ring

/-- The original Gaussian numerator has precisely the decoded complex
squared norm. This allows scale and conjugation before normalization. -/
theorem code_square (i z : PTm n) (h : Γ ⊢[PRAAx] le one (step z)) :
    Γ ⊢[PRAAx] normSq (coordinateCode i z) ≐ complexSquare i z := by
  apply deriveNat
  have u := ZT.toZ_eq (signed_square (two*i) z h)
  have v := ZT.toZ_eq (signed_square (succ (two*i)) z h)
  simp only [coordinateCode,normSq_code,complexSquare,Q.mk_add,map_add,pow_two]
  simp only [ZT.toZ_mul,ZT.toZ_ofNat] at u v
  rw [u,v]

/-- The square of the actual complex norm clears to the sum of the
two real-axis squares at the original common denominator. -/
theorem point_square (i E z : PTm n) (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] le one (step z)) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (qnormSq (coordinate i E z))
      (ZT.ofNat (complexSquare i z)) (denominator E z*denominator E z) := by
  have hden := Common.one_le_mul E (step z) hE h
  have rep := qnormSq_represents _ _ _ hden (ofGaussian_represents (coordinateCode i z) (denominator E z) hden)
  exact scalar_congr (.eqRefl _) (ZT.derive (by simpa only [ZT.toZ_ofNat] using natEq (code_square i z h)))
    (.eqRefl _) rep

private theorem axis_at (i x : PTm n) : inst2 axisSquareBody i x = axisSquare i x := by
  simp [axisSquareBody,inst2]

private theorem complex_at (i x : PTm n) : inst2 complexSquareBody i x = complexSquare i x := by
  simp [complexSquareBody,inst2]

/-- Summing the complex squared numerators covers every real axis once. -/
theorem total_square (D z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF complexSquareBody) D z ≐ ap2 (sumF axisSquareBody) (two*D) z := by
  ipra_induct_upto D using [subst_ap2,two]
  · have e : Γ ⊢[PRAAx] two*zero ≐ zero := mul_zero two
    exact (sum_zero _ _).eqTrans (((congrAp2 (sumF axisSquareBody) e (.eqRefl z)).eqTrans (sum_zero _ _)).eqSymm)
  · let i : PTm (n+1) := var 0
    let x := Syn.shift z
    let T := ap2 (sumF axisSquareBody) (two*i) x
    let r := axisSquare (two*i) x
    let s := axisSquare (succ (two*i)) x
    let ih := ap2 (sumF complexSquareBody) i x ≐ T
    let Δ := lt i (Syn.shift D) :: ih :: Γ.map Fm.shift
    have step : Δ ⊢[PRAAx] ap2 (sumF complexSquareBody) (succ i) x ≐ T+(r+s) := by
      refine (sum_succ' _ _ _).eqTrans ?_
      rw [complex_at]
      exact congrAdd Prf.hyp1 (.eqRefl _)
    have adj : Δ ⊢[PRAAx] ap2 (sumF axisSquareBody) (succ (two*i)) x ≐ T+r := by
      simpa only [T,r,axis_at] using (sum_succ' (Γ := Δ) axisSquareBody (two*i) x)
    have last : Δ ⊢[PRAAx] ap2 (sumF axisSquareBody) (two*succ i) x ≐ (T+r)+s := by
      refine (congrAp2 (sumF axisSquareBody) (by ipra_ring : Δ ⊢[PRAAx] two*succ i ≐ succ (succ (two*i))) (.eqRefl x)).eqTrans ?_
      refine (sum_succ' _ _ _).eqTrans ?_
      rw [axis_at]
      exact congrAdd adj (.eqRefl _)
    have final := step.eqTrans ((add_assoc T r s).eqSymm.eqTrans last.eqSymm)
    simpa only [Δ,ih,T,i,x,Syn.shift,two,one] using final

#print axioms point_square
#print axioms total_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedNodes

import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalDiagonalPrice
import IPRADerivations.Analysis.Polynomials.Products.RationalPrescribedWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOutsideRange

/-! # A pair of scalar corrections for the two selected blocks

Each multiplier pays precisely the signed difference between a projected
column cost and the available allowance below the common horizon. The
volume polynomial accounts for their product with multiplicity equal to
the selected rank. There is no first-column or exceptional block cost. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalMonicConstant (constant)
open RationalPolynomialDiagonal (amount amount_nonzero amount_prescribed amount_outside subst_amount)
open RationalPrimeValuation (nonzero value prescribed prescribed_nonzero prescribed_shift subst_prescribed)
open TerminalLatticeSample (liveRatio)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 2)} (a : Data 1) (L r : PTm 1) (z j : ZT 2) (N : PTm 1)

def leftDeficit := leftCost a L r (var 0) (var 1) j - z
def rightDeficit := rightCost a L r (var 0) (var 1) j zero - z
def leftAmount := prescribed (leftDeficit a L r z j) (var 0) N
def rightAmount := prescribed (rightDeficit a L r z j) (var 0) N
def uniformAmount := amount (leftAmount a L r z j N) (rightAmount a L r z j N) r
def uniformTop := constant (uniformAmount a L r z j N) a.degree

theorem uniform_live {Δ : List (Fm PTm 1)} (hm : Δ ⊢[PRAAx] le one a.degree) :
    Δ ⊢[PRAAx] liveRatio (uniformTop a L r z j N) (unitBottom a) a.degree :=
  scalar_live hm (amount_nonzero _ (prescribed_nonzero _ _ _) (prescribed_nonzero _ _ _))

theorem uniform_limits {d : PTm 2}
    (hp : Γ ⊢[PRAAx] prime (var 0))
    (out : Γ ⊢[PRAAx] le (Syn.shift N) (var 0) ⟶ primaryTests a L r (var 0) (var 1) z j d) :
    let x := Syn.shift (leftAmount a L r z j N)
    let y := Syn.shift (rightAmount a L r z j N)
    Γ ⊢[PRAAx] (nonzero x ⋏ zle (leftDeficit a L r z j) (value (var 0) x)) ⋏
      (nonzero y ⋏ zle (rightDeficit a L r z j) (value (var 0) y)) := by
  intro x y
  refine .andI (prescribed_shift _ _ hp (.impI ?_)) (prescribed_shift _ _ hp (.impI ?_))
  · have h := (out.wk.impE Prf.hyp0).andE₁
    unfold leftDeficit
    ipra_zle zsl h
  · have h := (out.wk.impE Prf.hyp0).andE₂
    unfold rightDeficit
    unfold rightCost PacketExponents.projected at h ⊢
    ipra_zle zsl h + 𝔞 d

private theorem same (e : ZT 2) : e.subst ![var 0,var 1] = e := by
  change (⟨inst2 e.pos (var 0) (var 1),inst2 e.neg (var 0) (var 1)⟩ : ZT 2) = e
  rw [inst2_vars,inst2_vars]

theorem uniform_price (hp : Γ ⊢[PRAAx] prime (var 0))
    (hi : Γ ⊢[PRAAx] lt (var 0) (Syn.shift N)) :
    Γ ⊢[PRAAx] ZT.eq (value (var 0) (Syn.shift (uniformAmount a L r z j N)))
      (ZT.ofNat (Syn.shift r) * (leftDeficit a L r z j + rightDeficit a L r z j)) := by
  have h := amount_prescribed (leftDeficit a L r z j) (rightDeficit a L r z j)
    (var 1) (Syn.shift N) (Syn.shift r) hp hi
  rw [same,same] at h
  simp only [uniformAmount,leftAmount,rightAmount,Syn.shift,subst_amount,subst_prescribed,Syn.subst_var]
  exact h

theorem uniform_outside (hp : Γ ⊢[PRAAx] prime (var 0))
    (hi : Γ ⊢[PRAAx] le (Syn.shift N) (var 0)) :
    Γ ⊢[PRAAx] ZT.eq (value (var 0) (Syn.shift (uniformAmount a L r z j N))) (ZT.ofNat zero) := by
  simp only [uniformAmount,leftAmount,rightAmount,Syn.shift,subst_amount,subst_prescribed,Syn.subst_var]
  exact amount_outside _ _ _ _ _ hp hi

#print axioms uniform_live
#print axioms uniform_limits
#print axioms uniform_price
#print axioms uniform_outside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents

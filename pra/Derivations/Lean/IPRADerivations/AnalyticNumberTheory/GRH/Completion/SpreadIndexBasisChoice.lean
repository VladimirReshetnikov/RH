import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisScales
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaRatios

/-! # The measured basis test from packet and ratio prices

The inverse frame, the filling, and the first selected column receive
their computed local weights. Reserve the remaining first-column
allowance for the volume. The two auxiliary packets determine the
gamma multiplier. All packet addresses refer to the final list. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalConstantMatrix (segment)
open RationalLocalClearing (Readout)
open RationalMatrixValuation (integral_optimalScale optimalScale_value)
open RationalPrimeValuation (value nonzero value_ratio)
open RationalWeightedLocal (one_of_value coefficients)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCrossScalar (rows)
open TerminalIndexSplit (scalar)
open ThetaCosts (factor)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSample (ratioData ratioList ratioPrice weighted_ratio auxiliaryBand)
open TerminalQuotientDomain (domain)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p x : PTm n} {z : ZT n}
variable (u : BasisExponents n) (a : Data 1) (L A B X Y r C : PTm 1) (t : Readout n)

def auxiliary (v : PacketExponents n) (a : Data 1) (cut r P : PTm 1) (p x : PTm n) :=
  auxiliaryBand p (scalar p v.extraResponse) (scalar p v.extraGroup) (scalarAt cut x)
    (scalarAt a.degree x) (scalarAt P x) (scalarAt a.classes x) (scalarAt a.coordinates x)
    (scalarAt a.columns x) (scalarAt a.group x) (scalarAt r x)

theorem extra_of_auxiliary (v : PacketExponents n) (P : PTm 1) (b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (src : Γ ⊢[PRAAx] auxiliary v a L r P p x) :
    let w := v.weights p (filling a p x) b
    Γ ⊢[PRAAx] w.extraBounds a L r P p x ⋏ nonzero w.extra := by
  have hf := optimalScale_value (scalarAt a.filling x) (scalarAt a.rows x)
    (scalarAt a.coordinates x) hp
  exact .andI (.andI (integral_optimalScale _ _ _ hp) src) (v.auxiliary_value b hp hf).andE₁

def tests (p x : PTm n) (z : ZT n) :=
  let c := scalarAt C x
  let w := u.costs a p x c z
  let T := a.basisCut (ratioList a L A B X Y) r C
  let F := scalarAt (normalized a.generator a.degree) x
  let m := scalarAt a.degree x
  u.budget a t p x c z ⋏ u.actions a T p x ⋏
    auxiliary u.left a T r a.conjugate p x ⋏ auxiliary u.right a T r a.original p x ⋏
    ratioPrice p w.gamma F (scalarAt A x) (scalarAt B x) m ⋏
    ratioPrice p w.volume F (scalarAt X x) (scalarAt Y x) m

theorem choice_of_factors (hp : Γ ⊢[PRAAx] prime p)
    (cost : Γ ⊢[PRAAx] u.budget a t p x (scalarAt C x) z)
    (actions : let T := a.basisCut (ratioList a L A B X Y) r C
               Γ ⊢[PRAAx] u.actions a T p x ⋏ auxiliary u.left a T r a.conjugate p x ⋏
                 auxiliary u.right a T r a.original p x)
    (g : Γ ⊢[PRAAx] coefficients p (u.costs a p x (scalarAt C x) z).gamma (factor a A B x)
      (scalarAt a.degree x))
    (d : Γ ⊢[PRAAx] coefficients p (u.costs a p x (scalarAt C x) z).volume (factor a X Y x)
      (scalarAt a.degree x)) :
    let w := u.costs a p x (scalarAt C x) z
    Γ ⊢[PRAAx] w.basisChoice (ratioData a L) (ratioList a L A B X Y) r C t
      p (scalar p z) x (inverse a t p x) := by
  intro w
  let T := a.basisCut (ratioList a L A B X Y) r C
  let b := first a p x (scalarAt C x)
  let v := z - u.initial a p x (scalarAt C x)
  ipra_rcases actions as ⟨act,la,ra⟩
  have left := extra_of_auxiliary a T r u.left a.conjugate b hp la
  have right := extra_of_auxiliary a T r u.right a.original b hp ra
  have vol : Γ ⊢[PRAAx] nonzero w.volume ⋏ ZT.eq (value p w.volume) v :=
    value_ratio _ _ _ hp
  have low : Γ ⊢[PRAAx] zle (u.initial a p x (scalarAt C x)) z := cost.andE₁
  have pos : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v := by
    unfold v
    ipra_zle zsl low
  refine .andI ?_ (.orI₂ (u.basis_prices a T t hp act cost))
  exact w.common_of_factors a L A B X Y (segment C a.support r (pred a.degree)) r p x
    left.andE₁ right.andE₁ left.andE₂ right.andE₂ vol.andE₁ (one_of_value hp vol pos) g d

theorem choice (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (field : Γ ⊢[PRAAx] domain
      (rows (scalarAt (normalized a.generator a.degree) x) (scalarAt a.degree x)) (scalarAt a.degree x))
    (f : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p
      (scalarAt (normalized a.generator a.degree) x) (scalarAt a.degree x))
    (src : Γ ⊢[PRAAx] u.tests a L A B X Y r C t p x z) :
    let w := u.costs a p x (scalarAt C x) z
    Γ ⊢[PRAAx] w.basisChoice (ratioData a L) (ratioList a L A B X Y) r C t
      p (scalar p z) x (inverse a t p x) := by
  dsimp only [tests] at src
  ipra_rcases src as ⟨cost,act,la,ra,g,d⟩
  exact u.choice_of_factors a L A B X Y r C t hp cost (.andI act (.andI la ra))
    (weighted_ratio hp hm field f g) (weighted_ratio hp hm field f d)

#print axioms choice_of_factors
#print axioms extra_of_auxiliary
#print axioms choice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents

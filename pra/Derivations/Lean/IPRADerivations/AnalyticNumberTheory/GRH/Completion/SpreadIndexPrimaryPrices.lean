import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexGammaTests

/-! # Evaluate the two primary costs before appending either ratio

The range check on each side makes the signed prices independent of
the volume, the auxiliary multiplier and the appended basis. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores stores_append stores_self subst_append)
open RationalAddressScale (inRange subst_inRange exponent_prefix)
open RationalPrimeValuation (value)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace TerminalLatticeSample

def primaryRange (L P c N G X : PTm n) :=
  inRange responseMap L (pairT P G) (c*G) X N ⋏ inRange groupMap L P c G one

ipra_subst primaryRange [subst_inRange]

theorem projected_prefix (p m k r : PTm n) (f b : ZT n) {L M P c N G X : PTm n}
    (hs : Γ ⊢[PRAAx] stores M zero L) (hr : Γ ⊢[PRAAx] primaryRange L P c N G X) :
    Γ ⊢[PRAAx] ZT.eq ((packetScales p M m P c N k G X r).projected f b)
      ((packetScales p L m P c N k G X r).projected f b) := by
  dsimp only [packetScales,TerminalIndexStack.PacketExponents.projected]
  apply ZT.derive
  simp only [ZT.toZ_add,ZT.toZ_eq (exponent_prefix m p hs hr.andE₁),
    ZT.toZ_eq (exponent_prefix m p hs hr.andE₂)]

#print axioms projected_prefix

end TerminalLatticeSample

namespace TerminalIndexStack.BasisExponents

open TerminalLatticeSample (primaryRange subst_primaryRange projected_prefix ratioList)

variable (a : Data 1) (L r : PTm 1)

def primaryRanges :=
  let side (P : PTm 1) := primaryRange L P a.classes a.coordinates a.group a.support
  side a.conjugate ⋏ side a.original

def leftCost (p x : PTm n) (j : ZT n) :=
  (packets a L r p x).left.projected (value p (filling a p x)) j

def rightCost (p x : PTm n) (j : ZT n) (d : PTm n) :=
  (packets a L r p x).right.projected (value p (filling a p x)) (j + ZT.ofNat d)

def primaryTests (p x : PTm n) (z j : ZT n) (d : PTm n) :=
  zle (leftCost a L r p x j) z ⋏ zle (rightCost a L r p x j d) z

theorem computed_costs (A B X Y C : PTm 1) (p x : PTm n) (j : ZT n) (d : PTm n)
    (hr : Γ ⊢[PRAAx] (primaryRanges a L).subst (fun _ => x)) :
    let u := computed a L A B X Y r C p x
    let f := value p (filling a p x)
    Γ ⊢[PRAAx] ZT.eq (u.left.projected f j) (leftCost a L r p x j) ⋏
      ZT.eq (u.right.projected f (j + ZT.ofNat d)) (rightCost a L r p x j d) := by
  intro u f
  let M := scalarAt (a.basisCut (ratioList a L A B X Y) r C) x
  have hs : Γ ⊢[PRAAx] stores M zero (scalarAt L x) := by
    simp only [M,scalarAt,Data.basisCut,ratioList,subst_append]
    exact stores_append _ (stores_append _ (stores_append _ (stores_self _)))
  simp only [primaryRanges,Fm.subst_and,subst_primaryRange] at hr
  exact .andI
    (projected_prefix p (scalarAt a.degree x) (scalarAt a.columns x) (scalarAt r x) f j hs hr.andE₁)
    (projected_prefix p (scalarAt a.degree x) (scalarAt a.columns x) (scalarAt r x) f
      (j + ZT.ofNat d) hs hr.andE₂)

#print axioms computed_costs

end TerminalIndexStack.BasisExponents

end LeanProofs.IPRA.AnalyticNumberTheory.GRH

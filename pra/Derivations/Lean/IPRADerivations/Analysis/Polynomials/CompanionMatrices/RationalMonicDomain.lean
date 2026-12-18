import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicKernel

/-! State the integral-domain property once per modulus. Both
operands are rational coefficient lists of degree below m in the
single-width representation. Their product is reduced by the actual
monic program. This is the only field property used to get full rank. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalQuotientDomain

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open RationalScalarRows (shaped)
open RationalSquareComposition (lift)
open RationalMonicRepresentation (regular)
open RationalMonicKernel (zeroAt subst_zeroAt witness annihilates nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (F G m : PTm n) :=
  Fm.all (rowShape (var 0) (Syn.shift m) zero ⟶
    zeroAt (productRemainder (Syn.shift F) (Syn.shift G) (var 0) (Syn.shift m)) (Syn.shift m) ⟶
    (zeroAt (Syn.shift G) (Syn.shift m) ⋎ zeroAt (var 0) (Syn.shift m)))

def domain (F m : PTm n) :=
  Fm.all (rowShape (var 0) (Syn.shift m) zero ⟶ row (Syn.shift F) (var 0) (Syn.shift m))

ipra_subst row [Syn.subst_shift,Syn.shift_subst]
ipra_subst domain [Syn.subst_shift,Syn.shift_subst]

theorem factors (F G H m : PTm n) (field : Γ ⊢[PRAAx] domain F m)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hh : Γ ⊢[PRAAx] rowShape H m zero)
    (h : Γ ⊢[PRAAx] zeroAt (productRemainder F G H m) m) :
    Γ ⊢[PRAAx] zeroAt G m ⋎ zeroAt H m := by
  ipra_specialize field at G as line with [hg] using [domain,subst_row]
  ipra_elim line at H with [hh,h] using [row,subst_rowShape,subst_zeroAt,subst_productRemainder]

theorem full (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (field : Γ ⊢[PRAAx] domain F m) (live : Γ ⊢[PRAAx] neg (zeroAt G m)) :
    Γ ⊢[PRAAx] regular (multiplicationMatrix F G m) m := by
  let A := multiplicationMatrix F G m
  ipra_cases (lt_or_le (rank (lift A m) m m) m) as [bad,ok] with [hm,len,hf,hg,field,live]
  · have h := annihilates F G m hm len hf hg bad
    have split := factors F G (witness F G m) m field hg (shaped _ _) h
    exact .botE _ (.orE split (live.wk.impE Prf.hyp0) ((nonzero A m bad).wk.impE Prf.hyp0))
  · exact le_antisymm (rank_bound _ _ _) ok

#print axioms full

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalQuotientDomain

namespace LeanProofs.IPRA.Analysis.RationalMonicDomain

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalQuotientDomain
  (row domain subst_row subst_domain factors full)

end LeanProofs.IPRA.Analysis.RationalMonicDomain

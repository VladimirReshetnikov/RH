import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryProfile
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryClass
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryBlocks

/-! # Exact norm of a primary weight

If C is an invertible irreducible companion of degree d and N = dr,
the sum of the squared primary weights on GL(N,p), multiplied by
p^N − 1, is r times the group order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (survivors)
open LeanProofs.IPRA.Foundations.SignedGram (square)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H r : PTm n}

theorem primary_norm (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (monus (pw p (d*r)) one) *
      (square primary).sum (survivors p (d*r) one) (standardInputs p d H r H))
      (ZT.ofNat (r * survivors p (d*r) one)) :=
  norm_of_homProfile h hn hr (primary_class _ h (companion_field h hr)) (primary_profile h hr)
    (primary_homProfile r h) (primary_companionTests h hn hr) (primary_top h hn hr)

#print axioms primary_norm

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

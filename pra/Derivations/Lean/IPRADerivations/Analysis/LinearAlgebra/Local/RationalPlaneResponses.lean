import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalSylvester

/-! # A common multiplier for all local Sylvester equations

The input is an arbitrary integral square matrix. A solution Z
must be integral, lie in the radical to the required precision,
and satisfy the equation with the two projector denominators.
All choices of frame and all residue labels come later. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open RationalBlockTriangular (matAdd subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixValuation (modAt subst_modAt bound subst_bound)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k H A K m X Z : PTm n}

def localResponse (p e k H A K m X Z : PTm n) :=
  let Y := sandwich (pw p e) A X m
  integralRect p Z m m ⋏
    bound p (matMul Z A m m m) m m (ZT.ofNat (e+k)) ⋏
    modAt p (e+k) (matMul A Z m m m) (scaleMat (natCode (pw p e)) Z m m) m m ⋏
    modAt p (e+(e+k)) (matAdd (twice p e (matMul K Z m m m) m) (scaleMat (natCode H) Y m m) m m)
      (twice p e (matMul Z K m m m) m) m m

def admitsResponse (p e k H A K m X : PTm n) :=
  Fm.ex (localResponse (Syn.shift p) (Syn.shift e) (Syn.shift k) (Syn.shift H)
    (Syn.shift A) (Syn.shift K) (Syn.shift m) (Syn.shift X) (var 0))

def allResponses (p e k H A K m : PTm n) :=
  Fm.all (integralRect (Syn.shift p) (var 0) (Syn.shift m) (Syn.shift m) ⟶
    admitsResponse (Syn.shift p) (Syn.shift e) (Syn.shift k) (Syn.shift H)
      (Syn.shift A) (Syn.shift K) (Syn.shift m) (var 0))

ipra_subst localResponse [subst_integralRect,subst_bound,subst_modAt,subst_matAdd,subst_matMul,
  subst_scaleMat,subst_natCode,subst_twice,subst_sandwich,subst_ap2]
ipra_subst admitsResponse [subst_localResponse]
ipra_subst allResponses [subst_integralRect,subst_admitsResponse]

theorem admits_of_response (resp : Γ ⊢[PRAAx] localResponse p e k H A K m X Z) :
    Γ ⊢[PRAAx] admitsResponse p e k H A K m X := by
  unfold admitsResponse
  ipra_witness Z using [subst_localResponse]
  exact resp

theorem response_at (h : Γ ⊢[PRAAx] allResponses p e k H A K m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) :
    Γ ⊢[PRAAx] admitsResponse p e k H A K m X := by
  ipra_elim h at X with [ix] using [allResponses,subst_integralRect,subst_admitsResponse]

#print axioms admits_of_response
#print axioms response_at

end LeanProofs.IPRA.Analysis.RationalSlicedFrame

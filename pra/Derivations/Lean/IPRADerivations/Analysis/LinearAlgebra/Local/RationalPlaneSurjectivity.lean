import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithFrame
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneResponses

/-! # Solving every scaled rectangular equation at a fixed precision

The same H works for every rectangular label. Choose the frame
once, embed each label, and compress its integral response. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixValuation (modAt subst_modAt)
open RationalRadicalConjugacy (embed subst_embed compress subst_compress)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k H m b r W T K A B C D U X Z : PTm n}

def solves (p k H W T b r X Z : PTm n) :=
  integralRect p Z b r ⋏ modAt p k (matAdd (matMul W Z b b r) (scaleMat (natCode H) X b r) b r)
    (matMul Z T b r r) b r

def soluble (p k H W T b r X : PTm n) :=
  Fm.ex (solves (Syn.shift p) (Syn.shift k) (Syn.shift H) (Syn.shift W) (Syn.shift T)
    (Syn.shift b) (Syn.shift r) (Syn.shift X) (var 0))

def scaledOnto (p k H W T b r : PTm n) :=
  Fm.all (integralRect (Syn.shift p) (var 0) (Syn.shift b) (Syn.shift r) ⟶
    soluble (Syn.shift p) (Syn.shift k) (Syn.shift H) (Syn.shift W) (Syn.shift T)
      (Syn.shift b) (Syn.shift r) (var 0))

ipra_subst solves [subst_integralRect,subst_modAt,subst_matAdd,subst_matMul,subst_scaleMat,subst_natCode]
ipra_subst soluble [subst_solves]
ipra_subst scaledOnto [subst_integralRect,subst_soluble]

theorem soluble_of_solves (h : Γ ⊢[PRAAx] solves p k H W T b r X Z) :
    Γ ⊢[PRAAx] soluble p k H W T b r X := by
  unfold soluble
  ipra_witness Z using [subst_solves]
  exact h

theorem soluble_at (h : Γ ⊢[PRAAx] scaledOnto p k H W T b r)
    (ix : Γ ⊢[PRAAx] integralRect p X b r) :
    Γ ⊢[PRAAx] soluble p k H W T b r X := by
  ipra_elim h at X with [ix] using [scaledOnto,subst_integralRect,subst_soluble]

theorem solves_of_response (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (ix : Γ ⊢[PRAAx] integralRect p X b r) (f : Γ ⊢[PRAAx] plane p e k A m b r B C D U)
    (resp : Γ ⊢[PRAAx] localResponse p e k H A K m (embed B U X m b r) Z) :
    Γ ⊢[PRAAx] solves p k H (compress C B K m b b) (compress U D K m r r) b r X
      (compress C D Z m b r) := by
  unfold plane at f
  unfold localResponse at resp
  ipra_obtain ⟨ib,ic,id,iu,cb,ud,_cd,_ub,part,ab,ua⟩ := f
  ipra_obtain ⟨iz,za,az,eq⟩ := resp
  exact .andI (compress_integral hp ic id iz)
    (local_sylvester hp ik ib ic id iu cb ud part ia ix iz ua ab za az eq)

theorem scaled_onto (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (f : Γ ⊢[PRAAx] plane p e k A m b r B C D U)
    (all : Γ ⊢[PRAAx] allResponses p e k H A K m) :
    Γ ⊢[PRAAx] scaledOnto p k H (compress C B K m b b) (compress U D K m r r) b r := by
  unfold scaledOnto
  ipra_enter [ix] with [hp,ia,ik,f,all] using [subst_integralRect,subst_soluble,subst_compress,
    subst_prime,subst_plane,subst_allResponses]
  have resp := response_at all (embed_integral hp f.andE₁ f.andE₂.andE₂.andE₂.andE₁ ix)
  unfold admitsResponse at resp
  ipra_rcases resp as ⟨z⟩ with [hp,ia,ik,ix,f] using [subst_localResponse,subst_embed,subst_soluble,
    subst_compress,subst_integralRect,subst_prime,subst_plane]
  exact soluble_of_solves (solves_of_response hp ia ik ix f z)

#print axioms soluble_of_solves
#print axioms soluble_at
#print axioms solves_of_response
#print axioms scaled_onto

end LeanProofs.IPRA.Analysis.RationalSlicedFrame

import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameExponent
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Core.EvalTactics

/-! # Pack six frame coordinates into the product of their bounds

The six colors distinguish cell ranks, product matrices, lifts,
residues in the definite complement, short vectors and isotropic
residues. Only the fourth bound grows with the corank. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

open LeanProofs.IPRA.Foundations
open FrameList (capacity subst_capacity)

structure FrameColors where
  cellRank : PTm 2
  products : PTm 2
  lift : PTm 2
  residue : PTm 2
  short : PTm 2
  isotropic : PTm 2

namespace FrameColors

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameColors}
variable {N x b n j f i k a h : PTm q} {K : PTm 2}

def fits (C : FrameColors) (i x b n j f : PTm q) :=
  let X := pw b (two * pw n (num 3) * f)
  lt (inst2 C.cellRank i x) (pw b (two*f)) ⋏
  lt (inst2 C.products i x) (pw b (num 270 * pw n (num 3) * f)) ⋏
  lt (inst2 C.lift i x) (pw X n) ⋏
  lt (inst2 C.residue i x) (pw X (j*n)) ⋏
  lt (inst2 C.short i x) (pw b (num 366 * pw n (num 4) * f)) ⋏
  lt (inst2 C.isotropic i x) (pw X (n*n))

def same (C : FrameColors) (i k x : PTm q) :=
  inst2 C.cellRank i x ≐ inst2 C.cellRank k x ⋏ inst2 C.products i x ≐ inst2 C.products k x ⋏
  inst2 C.lift i x ≐ inst2 C.lift k x ⋏ inst2 C.residue i x ≐ inst2 C.residue k x ⋏
  inst2 C.short i x ≐ inst2 C.short k x ⋏ inst2 C.isotropic i x ≐ inst2 C.isotropic k x

def pack (C : FrameColors) (i x b n j f : PTm q) :=
  let X := pw b (two * pw n (num 3) * f)
  let u := pw b (num 270 * pw n (num 3) * f) * inst2 C.cellRank i x + inst2 C.products i x
  let v := pw X n * u + inst2 C.lift i x
  let w := pw X (j*n) * v + inst2 C.residue i x
  let z := pw b (num 366 * pw n (num 4) * f) * w + inst2 C.short i x
  pw X (n*n) * z + inst2 C.isotropic i x

ipra_subst fits
ipra_subst same
ipra_subst pack

private theorem step {u v U V : PTm q} (hu : Γ ⊢[PRAAx] lt u U) (hv : Γ ⊢[PRAAx] lt v V) :
    Γ ⊢[PRAAx] lt (V*u+v) (U*V) :=
  lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (.eqRefl _) (FiniteSetExponential.pair_lt hu hv)

theorem pack_lt (ok : Γ ⊢[PRAAx] C.fits i x b n j f) :
    Γ ⊢[PRAAx] lt (C.pack i x b n j f) (capacity b n j f) := by
  unfold fits at ok
  ipra_rcases ok as ⟨c,p,l,r,s,z⟩
  have h := step (step (step (step (step c p) l) r) s) z
  unfold capacity
  exact lt_congr (.eqRefl _) (by ipra_ring) h

theorem unpack (hi : Γ ⊢[PRAAx] C.fits i x b n j f) (hk : Γ ⊢[PRAAx] C.fits k x b n j f)
    (e : Γ ⊢[PRAAx] C.pack i x b n j f ≐ C.pack k x b n j f) :
    Γ ⊢[PRAAx] C.same i k x := by
  unfold fits at hi hk
  ipra_rcases hi as ⟨_ci,pi,li,ri,si,zi⟩
  ipra_rcases hk as ⟨_ck,pk,lk,rk,sk,zk⟩
  unfold pack at e
  have z := euclid_unique e zi zk
  have s := euclid_unique z.andE₁ si sk
  have r := euclid_unique s.andE₁ ri rk
  have l := euclid_unique r.andE₁ li lk
  have p := euclid_unique l.andE₁ pi pk
  exact .andI p.andE₁ (.andI p.andE₂ (.andI l.andE₂ (.andI r.andE₂ (.andI s.andE₂ z.andE₂))))

#print axioms pack_lt
#print axioms unpack

end FrameColors
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

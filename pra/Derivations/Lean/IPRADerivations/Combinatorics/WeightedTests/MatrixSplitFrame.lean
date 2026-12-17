import IPRADerivations.Combinatorics.WeightedTests.MatrixSeedTransport
import IPRADerivations.Combinatorics.WeightedTests.MatrixDualNeutral
import IPRADerivations.Combinatorics.WeightedTests.SpreadMatrixKernel

/-! # Dual starting columns for a split form

Order the coordinates as e₀,…,eᵣ₋₁, z, e*₀,…,e*ᵣ₋₁, v, then the
remaining middle coordinates. Only the first r+1 columns are needed.
The e columns map to the corresponding e*, and z has coefficients
−N and −1 on z and v. Row coefficients are reduced by the dot product. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (dot dot_basis dot_comm dot_zero subst_dot digit matVec_lt matVec_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A E : PTm 2} {q d f z j i r N : PTm n}

open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one)

def splitRow (q r N i : PTm n) :=
  sel (ltBit i r) zero (sel (eqb i r) (pred q * N * pw q r)
    (sel (ltBit i (succ r+r)) (pw q (monus i (succ r)))
      (sel (eqb i (succ r+r)) (pred q * pw q r) zero)))

ipra_subst splitRow [sel,subst_ltBit,subst_eqb,pw]

def splitFrame : PTm 2 :=
  let w := sndT (sndT (var 1))
  let data := sndT (sndT (sndT w))
  splitRow (fstT w) (fstT data) (sndT data) (var 0)

theorem splitFrame_at (q d z r N g j i : PTm n) :
    let w := space q d (pairT z (pairT r N))
    Γ ⊢[PRAAx] inst2 splitFrame i (atRow g j w) ≐ splitRow q r N i := by
  dsimp only
  ipra_eval [splitFrame,atRow,space,subst_splitRow]

theorem splitRow_zero (q N : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] splitRow q r N i ≐ zero :=
  sel_one ((lt_bit_one_iff _ _).iffMpr hi)

theorem splitFrame_zero (d z N j x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i r) (hd : Γ ⊢[PRAAx] lt i d) :
    let w := space q d (pairT z (pairT r N))
    Γ ⊢[PRAAx] digit q (valAt splitFrame q d zero j w x) i ≐ zero := by
  intro w
  refine (matVec_at _ _ _ hq hd).eqTrans ?_
  have row := (splitFrame_at q d z r N zero j i).eqTrans (splitRow_zero q N hi)
  ipra_rw [row,dot_comm,dot_zero,rem_zero] using [subst_dot,rem]

theorem splitFrame_pair (hq : Γ ⊢[PRAAx] le two q) (hr : Γ ⊢[PRAAx] le one r)
    (hd : Γ ⊢[PRAAx] le one d)
    (idA : Γ ⊢[PRAAx] neutral A q d f (space q d (pairT z (pairT r N))))
    (idE : Γ ⊢[PRAAx] neutral E q d f (space q d (pairT z (pairT r N))))
    (hj : Γ ⊢[PRAAx] lt j f) :
    let w := space q d (pairT z (pairT r N))
    Γ ⊢[PRAAx] value A (seedRows E splitFrame) q d zero zero j w one one ≐ zero := by
  intro w
  have pos := le_trans Common.one_le_two hq
  have one_lt : Γ ⊢[PRAAx] lt one (pw q d) :=
    lt_congr (pw_zero q) (.eqRefl _) (ResiduePivot.basis_lt hq (j := zero) hd)
  let x := valAt splitFrame q d zero j w one
  have bound : Γ ⊢[PRAAx] lt x (pw q d) := matVec_lt _ _ _ _ pos
  have dual := (seed_value E splitFrame zero j d (pairT z (pairT r N)) one pos).eqTrans
    (neutral_at idE hj bound)
  have e := dot_basis x hq (j := zero) hd
  ipra_rw [pw_zero] at e using [subst_dot]
  unfold value
  ipra_rw [neutral_at idA hj one_lt,dual,e] using [subst_dot,rem]
  exact (congrAp2 remF (splitFrame_zero d z N j one pos (i := zero) hr hd) (.eqRefl _)).eqTrans
    (rem_zero _)

#print axioms splitFrame_zero
#print axioms splitFrame_pair

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

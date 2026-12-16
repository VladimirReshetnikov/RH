import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueLinear
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueZeroForm

/-! # A computed family of permutations for the residue tiling -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open GRH.HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L Q : PTm 2} {q k z a : PTm n}

def width (z : PTm n) := fstT (sndT (sndT z))
ipra_subst width

def translate (L Q : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  let q := inst2 (formModulus Q) zero z
  plusVec q (width z) (var 0) (stepVec L q (width z) z (fstT (var 1)))

def undo (L Q : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  let q := inst2 (formModulus Q) zero z
  minusVec q (width z) (var 0) (stepVec L q (width z) z (fstT (var 1)))

theorem translate_at (L : PTm 2) (i a : PTm n)
    (read : Γ ⊢[PRAAx] inst2 (formModulus Q) zero z ≐ q)
    (size : Γ ⊢[PRAAx] width z ≐ k) :
    Γ ⊢[PRAAx] inst2 (translate L Q) i (pairT a z) ≐ plusVec q k i (stepVec L q k z a) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT a z] (translate L Q) ≐ _
  simp only [translate,subst_plusVec,subst_stepVec,subst_width,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,PTm.subst_zero,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair _ _,fst_pair _ _,read,size] using [subst_plusVec,subst_stepVec,subst_width,subst_inst2]

theorem undo_at (L : PTm 2) (i a : PTm n)
    (read : Γ ⊢[PRAAx] inst2 (formModulus Q) zero z ≐ q)
    (size : Γ ⊢[PRAAx] width z ≐ k) :
    Γ ⊢[PRAAx] inst2 (undo L Q) i (pairT a z) ≐ minusVec q k i (stepVec L q k z a) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT a z] (undo L Q) ≐ _
  simp only [undo,subst_minusVec,subst_stepVec,subst_width,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,PTm.subst_zero,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair _ _,fst_pair _ _,read,size] using [subst_minusVec,subst_stepVec,subst_width,subst_inst2]

theorem translation_inverse (L : PTm 2) (a : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (read : Γ ⊢[PRAAx] inst2 (formModulus Q) zero z ≐ q)
    (size : Γ ⊢[PRAAx] width z ≐ k) :
    Γ ⊢[PRAAx] boundedLeftInverse (translate L Q) (undo L Q) (pw q k) (pairT a z) := by
  unfold boundedLeftInverse
  ipra_enter [hi] with [hq,read,size] using [subst_inst2,subst_width,subst_pairT]
  ipra_rw [translate_at L _ _ read size,undo_at L _ _ read size] using [subst_inst2]
  exact .andI (plusVec_lt _ _ _ hq) (minus_plusVec _ hq hi)

theorem translation_shift (hp : Γ ⊢[PRAAx] prime q)
    (read : Γ ⊢[PRAAx] inst2 (formModulus Q) zero z ≐ q)
    (size : Γ ⊢[PRAAx] width z ≐ k)
    (h : Γ ⊢[PRAAx] linearForm L q k z) (nz : Γ ⊢[PRAAx] neg (zeroForm L (pw q k) q z))
    (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] shiftAt L (translate L Q) (pw q k) q a z := by
  unfold shiftAt
  ipra_enter [hi] with [hp,read,size,h,nz,ha] using [Fermat.subst_prime,subst_inst2,subst_width,
    subst_pairT,subst_linearForm,subst_zeroForm]
  ipra_rw [translate_at L _ _ read size] using [subst_inst2]
  exact translate_value hp h nz ha hi

theorem direction_of_linear (hp : Γ ⊢[PRAAx] prime q)
    (read : Γ ⊢[PRAAx] inst2 (formModulus Q) zero z ≐ q)
    (size : Γ ⊢[PRAAx] width z ≐ k)
    (h : Γ ⊢[PRAAx] linearForm L q k z) (nz : Γ ⊢[PRAAx] neg (zeroForm L (pw q k) q z)) :
    Γ ⊢[PRAAx] unitDirection L (translate L Q) (undo L Q) (pw q k) q z := by
  unfold unitDirection
  ipra_enter [ha] with [hp,read,size,h,nz] using [Fermat.subst_prime,subst_inst2,subst_width,
    subst_linearForm,subst_zeroForm,subst_boundedLeftInverse,subst_shiftAt]
  exact .andI (translation_inverse L _ (le_trans Common.one_le_two hp.andE₁) read size)
    (translation_shift hp read size h nz ha)

def linearTest (A : PTm 3) (L : PTm 2) (q k z : PTm n) :=
  detects (colB A) L (pw q k) q z ⋏ linearForm L q k z

def linearRows (A : PTm 3) (L : PTm 2) (G q j k t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ linearTest A L (Syn.shift q) (Syn.shift k)
    (pairT (var 0) (pairT (Syn.shift j) (pairT (Syn.shift k) (Syn.shift t)))))

ipra_subst linearTest
ipra_subst linearRows [Syn.subst_shift,Syn.shift_subst]

theorem directions_of_linear {A : PTm 3} {G j t : PTm n}
    (hp : Γ ⊢[PRAAx] prime q) (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (h : Γ ⊢[PRAAx] linearRows A L G q j k t) :
    Γ ⊢[PRAAx] directions A L Q (translate L Q) (undo L Q) G j k t := by
  unfold directions
  ipra_enter [hs] with [hp,read] using [Fermat.subst_prime,subst_inst2,subst_directionAt]
  have r := h.allOpen.wk.impE hs
  dsimp only [directionAt]
  ipra_rw [read] using [subst_detects,subst_zeroForm,subst_unitDirection]
  refine .andI r.andE₁ (.impI (direction_of_linear hp.wk
    ((formModulus_at _ _ _ _ _).eqTrans read.wk) ?_ r.andE₂.wk .hyp0))
  unfold width
  ipra_pair_simp

#print axioms directions_of_linear
#print axioms direction_of_linear
#print axioms translation_inverse

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

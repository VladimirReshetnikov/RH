import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedAxisOperator

/-! # Scaling and multiplying an array on both sides, phase by phase

For each phase we first scale every entry, then act on columns, then
on rows. The row operator represents the transpose of the desired
right factor. The same arithmetic vector of length R·C·m is used
throughout, with the phase as its fastest varying index. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedTwoSidedAction

open_ipra

open GaussianNamedAxisOperator (Op ready subst_ready scale subst_scale act transport positive earlier)
open GaussianNamedAxisAction (data address subst_data)
open GaussianEnergyShell (threshold vector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bundle (x y z : PTm n) := pairT x (pairT y z)

def valid (s l q : Op) (R C m y z : PTm n) :=
  ready s m one (fstT y) (fstT z) ⋏
    ready l m R (fstT (sndT y)) (fstT (sndT z)) ⋏ ready q m C (sndT (sndT y)) (sndT (sndT z))

def nameF (s l q : Op) (f : PR 2) (t : PTm 2) :=
  act q (act l (act s f t) address) address

def scaled (m x y : PTm n) := data one one m m x (fstT y)
def left (R C m x y : PTm n) := data R R (C*m) m (scaled m x y) (fstT (sndT y))
def output (R C m x y : PTm n) := data C C m m (left R C m x y) (sndT (sndT y))

def first (s : Op) (m z B : PTm n) := scale s m one (fstT z) B
def second (s l : Op) (R m z B : PTm n) := scale l m R (fstT (sndT z)) (first s m z B)
def factor (s l q : Op) (R C m z B : PTm n) := scale q m C (sndT (sndT z)) (second s l R m z B)

ipra_subst bundle
ipra_subst valid [subst_ready,one]
ipra_subst scaled [subst_data,one]
ipra_subst left [subst_data,subst_scaled]
ipra_subst output [subst_data,subst_left]
ipra_subst first [subst_scale,one]
ipra_subst second [subst_scale,subst_first]
ipra_subst factor [subst_scale,subst_second]

theorem assemble (s l q : Op) (R C m a b y z p v : PTm n)
    (hs : Γ ⊢[PRAAx] ready s m one a b) (hl : Γ ⊢[PRAAx] ready l m R y z)
    (hq : Γ ⊢[PRAAx] ready q m C p v) :
    Γ ⊢[PRAAx] valid s l q R C m (bundle a y p) (bundle b z v) := by
  unfold valid bundle
  ipra_rw [fst_pair a (pairT y p),fst_pair b (pairT z v),snd_pair a (pairT y p),
    snd_pair b (pairT z v),fst_pair y p,fst_pair z v,snd_pair y p,snd_pair z v] using [subst_ready]
  exact .andI hs (.andI hl hq)

theorem factor_positive (s l q : Op) (R C m z B : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (factor s l q R C m z B) :=
  positive q _ _ _ _ (positive l _ _ _ _ (positive s _ _ _ _ hb))

theorem earlier_cut (s l q : Op) (R C m z B w : PTm n) :
    Γ ⊢[PRAAx] le (threshold w (two*B)) (threshold w (two*factor s l q R C m z B)) :=
  le_trans (earlier s m one (fstT z) B w)
    (le_trans (earlier l m R (fstT (sndT z)) (first s m z B) w)
      (earlier q m C (sndT (sndT z)) (second s l R m z B) w))

theorem apply_vector (s l q : Op) (f : PR 2) (t : PTm 2) (R C m x y z r B w base : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ok : Γ ⊢[PRAAx] valid s l q R C m y z)
    (hb : Γ ⊢[PRAAx] le one B)
    (cut : Γ ⊢[PRAAx] le (threshold w (two*factor s l q R C m z B)) (fstT base))
    (src : Γ ⊢[PRAAx] vector f t (R*C*m) x r base (two*B)) :
    Γ ⊢[PRAAx] vector (nameF s l q f t) address (R*C*m) (output R C m x y)
      r base (two*factor s l q R C m z B) := by
  have c₂ := le_trans (earlier q m C (sndT (sndT z)) (second s l R m z B) w) cut
  have c₁ := le_trans (earlier l m R (fstT (sndT z)) (first s m z B) w) c₂
  have h₁ := positive s m one (fstT z) B hb
  have h₂ := positive l m R (fstT (sndT z)) (first s m z B) h₁
  have scaledVec := transport s f t (R*C) one m m (R*C*m) x _ _ r B w base
    (congrMul (Common.mul_one_right' _) (.eqRefl _)) hm ok.andE₁ hb c₁ src
  have leftVec := transport l (act s f t) address one R (C*m) m (R*C*m)
    (scaled m x y) _ _ r (first s m z B) w base (by ipra_ring) hm ok.andE₂.andE₁ h₁ c₂ scaledVec
  exact transport q (act l (act s f t) address) address R C m m (R*C*m)
    (left R C m x y) _ _ r (second s l R m z B) w base (.eqRefl _) hm ok.andE₂.andE₂ h₂ cut leftVec

#print axioms assemble
#print axioms factor_positive
#print axioms earlier_cut
#print axioms apply_vector

end LeanProofs.IPRA.Analysis.GaussianNamedTwoSidedAction

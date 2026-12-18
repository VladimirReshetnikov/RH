import IPRADerivations.Combinatorics.FiniteRetraction
import IPRADerivations.Foundations.BoundedClassRows
import IPRADerivations.Foundations.QuotientCoordinates

/-! # Pack the first R classes into a rectangle

Within-class positions are the rows and class numbers are the
columns. The decoder needs to work only on the selected classes. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds size_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E A D : PTm 3} {N R z h a i j r : PTm n}

def data (N R z : PTm n) := pairT (pairT N R) z

def pack (E A : PTm 3) : PTm 2 :=
  let N := fstT (fstT (var 1))
  let R := sndT (fstT (var 1))
  point E A N (sndT (var 1)) (quo (var 0) R) (rem (var 0) R)

def unpack (E D : PTm 3) : PTm 2 :=
  let N := fstT (fstT (var 1))
  let R := sndT (fstT (var 1))
  let z := sndT (var 1)
  offset E D N z (var 0)*R + index E N z (var 0)

ipra_subst data

theorem pack_at (E A : PTm 3) (N R z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pack E A) i (data N R z) ≐ point E A N z (quo i R) (rem i R) := by
  ipra_eval [pack,data,subst_point,quo,rem]

theorem unpack_at (E D : PTm 3) (N R z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (unpack E D) i (data N R z) ≐ offset E D N z i*R + index E N z i := by
  ipra_eval [unpack,data,subst_offset,subst_index]

theorem pack_pair (E A : PTm 3) (N z a : PTm n) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] inst2 (pack E A) (a*R+j) (data N R z) ≐ point E A N z a j := by
  have qr := div_mod_unique_at (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hj))
    (congrAdd (mul_comm a R) (.eqRefl j)) hj
  refine (pack_at _ _ _ _ _ _).eqTrans ?_
  ipra_rw [qr.andE₁,qr.andE₂] using [subst_point]

theorem pack_spec (u : Γ ⊢[PRAAx] uniform E A D N h z)
    (hr : Γ ⊢[PRAAx] le R (size E N z)) (hi : Γ ⊢[PRAAx] lt i (h*R)) :
    let t := data N R z
    let j := inst2 (pack E A) i t
    Γ ⊢[PRAAx] lt j N ⋏ inst2 (unpack E D) j t ≐ i ⋏ lt (index E N z j) R := by
  dsimp only
  ipra_rw [pack_at] using [subst_inst2,subst_index]
  have qr := QuotientCoordinates.bounds h R i hi
  have p := point_spec u qr.andE₁ (lt_of_lt_of_le qr.andE₂ hr)
  have nz := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) qr.andE₂)
  refine .andI p.andE₁ (.andI ((unpack_at _ _ _ _ _ _).eqTrans ?_)
    (lt_congr p.andE₂.andE₁.eqSymm (.eqRefl _) qr.andE₂))
  exact (congrAdd ((congrMul p.andE₂.andE₂ (.eqRefl R)).eqTrans (mul_comm _ _))
    p.andE₂.andE₁).eqTrans (div_mod_at nz).andE₁.eqSymm

theorem unpack_spec (u : Γ ⊢[PRAAx] uniform E A D N h z)
    (hi : Γ ⊢[PRAAx] lt i N) (sel : Γ ⊢[PRAAx] lt (index E N z i) R) :
    let t := data N R z
    let j := inst2 (unpack E D) i t
    Γ ⊢[PRAAx] lt j (h*R) ⋏ inst2 (pack E A) j t ≐ i := by
  dsimp only
  ipra_rw [unpack_at] using [subst_inst2]
  have e := offset_spec u hi
  exact .andI (Order.mul_add_lt_mul e.andE₁ sel) ((pack_pair _ _ _ _ _ sel).eqTrans e.andE₂)

theorem embeds_pack (u : Γ ⊢[PRAAx] uniform E A D N h z) (hr : Γ ⊢[PRAAx] le R (size E N z)) :
    Γ ⊢[PRAAx] embeds (pack E A) (unpack E D) (h*R) N (data N R z) := by
  unfold embeds
  ipra_enter [hi] with [u,hr] using [subst_uniform,subst_data,subst_size,subst_inst2]
  have e := pack_spec u hr hi
  exact .andI e.andE₁ e.andE₂.andE₁

theorem size_mul (u : Γ ⊢[PRAAx] uniform E A D N h z) :
    Γ ⊢[PRAAx] N ≐ h*size E N z := by
  refine size_eq (F := unpack E D) (G := pack E A) (x := data N (size E N z) z)
    ?_ (embeds_pack u (le_refl _))
  unfold embeds
  ipra_enter [hi] with [u] using [subst_uniform,subst_data,subst_size,subst_inst2]
  exact unpack_spec u hi (index_spec u.andE₁ hi).andE₂

#print axioms pack_pair
#print axioms pack_spec
#print axioms unpack_spec
#print axioms embeds_pack
#print axioms size_mul

end LeanProofs.IPRA.Foundations.BoundedClasses

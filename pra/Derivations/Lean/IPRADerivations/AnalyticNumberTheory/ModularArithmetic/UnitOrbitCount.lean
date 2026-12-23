import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitEnumeration
import IPRADerivations.Foundations.BoundedSections

/-! # The number of cycles of a modular unit

List the sites in blocks, one block for each chosen representative.
The width is the order of the multiplier. Encoding and decoding
are inverse on the two bounded intervals, so their sizes agree. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.Foundations.BoundedInverse (sectionInto size_of_sections)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D a s : PTm n}

def serial (f : PTm 2) (D a x s : PTm n) :=
  ord a D * cycleIndex f D a x s + offset f D a x s
def visit (f : PTm 2) (D a x u : PTm n) :=
  site D a (leader f D a x (quo u (ord a D))) (rem u (ord a D))

ipra_subst serial [ord,Order.mu,Search.mu,phi,subst_pairT,subst_ap2,subst_cycleIndex,subst_offset]
ipra_subst visit [ord,Order.mu,Search.mu,phi,subst_pairT,subst_ap2,quo,rem,subst_leader,subst_site]

theorem visit_serial (f : PTm 2) (x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let u := serial f D a x s
    Γ ⊢[PRAAx] lt u (ord a D * cycleCount f D a x) ⋏ visit f D a x u ≐ s := by
  intro u
  ipra_rcases recover f x hD cop hs as ⟨hj,hi,back⟩
  have split := div_mod_unique_at (Common.succ_pos _) (.eqRefl u) hi
  refine .andI (lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (mul_comm _ _)
    (LeanProofs.IPRA.Order.mul_add_lt_mul hj hi)) ?_
  unfold visit
  ipra_rw [split.andE₁,split.andE₂] using [subst_site,subst_leader]
  exact back

theorem serial_visit (f : PTm 2) (x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (ord a D * cycleCount f D a x)) :
    let t := visit f D a x s
    Γ ⊢[PRAAx] lt t (phi D) ⋏ serial f D a x t ≐ s := by
  have pos : Γ ⊢[PRAAx] ord a D ≐ succ (pred (ord a D)) := Common.succ_pos _
  have split := div_mod_at (x := s) pos
  have posn := locate f x hD cop (Division.quo_lt_of_lt_mul pos hs) split.andE₂
  exact .andI posn.andE₁ ((congrAdd (congrMul (.eqRefl _) posn.andE₂.andE₁)
    posn.andE₂.andE₂).eqTrans split.andE₁.eqSymm)

def encode (f : PTm 2) : PTm 2 :=
  serial f (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def decode (f : PTm 2) : PTm 2 :=
  visit f (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

theorem encode_at (f : PTm 2) (D a x s : PTm n) :
    Γ ⊢[PRAAx] inst2 (encode f) s (parameters D a x) ≐ serial f D a x s := by
  ipra_eval [encode,parameters,subst_serial]

theorem decode_at (f : PTm 2) (D a x s : PTm n) :
    Γ ⊢[PRAAx] inst2 (decode f) s (parameters D a x) ≐ visit f D a x s := by
  ipra_eval [decode,parameters,subst_visit]

theorem count_cycles (f : PTm 2) (x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one) :
    Γ ⊢[PRAAx] ord a D * cycleCount f D a x ≐ phi D := by
  refine size_of_sections (f := decode f) (g := encode f)
    (x := parameters D a x) (y := parameters D a x) ?_ ?_
  · unfold sectionInto
    ipra_enter [hs] with [hD] using [subst_parameters,subst_cycleCount,ord,Order.mu,Search.mu,phi]
    ipra_scope i sh Δ shifting [x]
    ipra_rw [decode_at,encode_at] using [subst_inst2]
    exact serial_visit f x' hD (shift_coprime cop).wk hs
  · unfold sectionInto
    ipra_enter [hs] with [hD] using [subst_parameters,subst_cycleCount,ord,Order.mu,Search.mu,phi]
    ipra_scope i sh Δ shifting [x]
    ipra_rw [encode_at,decode_at] using [subst_inst2]
    exact visit_serial f x' hD (shift_coprime cop).wk hs

theorem cycle_count_eq_quo (f : PTm 2) (x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one) :
    Γ ⊢[PRAAx] cycleCount f D a x ≐ quo (phi D) (ord a D) :=
  (Division.quo_eq_mul (Common.succ_pos _) (count_cycles f x hD cop).eqSymm).eqSymm

#print axioms cycle_count_eq_quo
#print axioms visit_serial
#print axioms serial_visit
#print axioms encode_at
#print axioms decode_at
#print axioms count_cycles

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeOrderPairs

/-! # Cover both signs of every unit label

Start at each representative for multiplication by p² with positive
sign. Each step multiplies the residue by p and switches the sign.
For the negative copy of a requested label, recover the preceding
label at an even step and advance once. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_left coprime_pow_left)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open ModularArithmetic (even_power_square)
open OppositeOrder (order paired_order)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D s t k : PTm n}

def previous (D p s : PTm n) := site D p s (pred (phi D))
ipra_subst previous [subst_site,phi,subst_ap2]

theorem previous_step (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let u := previous D p s
    Γ ⊢[PRAAx] lt u (phi D) ⋏ site D p u one ≐ s := by
  have pos := Common.pos_of_one_le hD
  have step := site_add (pred (phi D)) one hD cop hs
  ipra_rw [← succ_eq_add_one,← Order.phi_pos pos] at step using [subst_site]
  exact .andI (site_lt _ hD cop hs) (step.eqTrans
    (site_of_order_dvd hD cop hs (Order.order_dvd_totient cop pos)))

theorem read_site (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (ht : Γ ⊢[PRAAx] lt t (phi D)) (hit : Γ ⊢[PRAAx] site D p t k ≐ s) :
    Γ ⊢[PRAAx] rem (label D t * pw p k) D ≐ label D s := by
  have a := unit_action_of_coprime hD (coprime_pow_left cop k) ht
  exact (rem_of_eq (mul_comm _ _)).eqTrans
    (a.andE₂.eqSymm.eqTrans (entry_congr (.eqRefl (labels D)) hit))

theorem even_step (f : PTm 2) (x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let j := cycleIndex f D (p*p) x s
    let t := leader f D (p*p) x j
    let i := offset f D (p*p) x s
    Γ ⊢[PRAAx] lt j (cycleCount f D (p*p) x) ⋏ lt i (ord (p*p) D) ⋏
      site D p t (two*i) ≐ s := by
  have h := recover f x hD (coprime_mul_left cop cop) hs
  have r := h.andE₂.andE₂
  unfold site at r
  ipra_rw [even_power_square] at r using [subst_entry,subst_unitAction]
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ r)

theorem even_label (f : PTm 2) (x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let j := cycleIndex f D (p*p) x s
    let t := leader f D (p*p) x j
    let i := offset f D (p*p) x s
    Γ ⊢[PRAAx] lt j (cycleCount f D (p*p) x) ⋏ lt i (ord (p*p) D) ⋏
      rem (label D t * pw p (two*i)) D ≐ label D s := by
  ipra_rcases even_step f x hD cop hs as ⟨hj,hi,hit⟩
  exact .andI hj (.andI hi (read_site hD cop (leader_spec f x hj).andE₁ hit))

theorem odd_label (f : PTm 2) (x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let u := previous D p s
    let j := cycleIndex f D (p*p) x u
    let t := leader f D (p*p) x j
    let i := offset f D (p*p) x u
    Γ ⊢[PRAAx] lt j (cycleCount f D (p*p) x) ⋏ lt i (ord (p*p) D) ⋏
      rem (label D t * pw p (succ (two*i))) D ≐ label D s := by
  intro u j t i
  have back := previous_step hD cop hs
  ipra_rcases even_step f x hD cop back.andE₁ as ⟨hj,hi,hit⟩
  have ht := (leader_spec f x hj).andE₁
  have step := site_add (two*i) one hD cop ht
  ipra_rw [← succ_eq_add_one,hit] at step using [subst_site]
  exact .andI hj (.andI hi (read_site hD cop ht (step.eqSymm.eqTrans back.andE₂)))

theorem last_step_lt {i : PTm n} (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (even : Γ ⊢[PRAAx] dvd two (order p D)) (hi : Γ ⊢[PRAAx] lt i (ord (p*p) D)) :
    Γ ⊢[PRAAx] lt (succ (two*i)) (order p D) :=
  le_congr (Common.two_mul_succ i) (paired_order hD cop even).eqSymm (mul_le_mul_left two hi)

#print axioms previous_step
#print axioms read_site
#print axioms even_step
#print axioms even_label
#print axioms odd_label
#print axioms last_step_lt

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

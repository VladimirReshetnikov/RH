import IPRADerivations.Combinatorics.OccupancyShift
import IPRADerivations.Foundations.ThreeBlocks

/-! # Uniform column increments for three blocks of diagrams

The same increment works for the whole family whenever it works
for each of its three constituent profiles. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.Combinatorics.Occupancy

open_ipra
open LeanProofs.IPRA.Foundations.ThreeBlocks (body data subst_data first middle last)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N L B W x y : PTm n} {f g h : PTm 2}

theorem three_prepend (p a b : PTm n)
    (hf : Γ ⊢[PRAAx] prepend f f N L B x y)
    (hg : Γ ⊢[PRAAx] prepend g g N L B x y)
    (hh : Γ ⊢[PRAAx] prepend h h N L B x y) :
    Γ ⊢[PRAAx] prepend (body f g h) (body f g h) N L B
      (pairT p (data a b x)) (pairT p (data a b y)) := by
  refine .andI hf.andE₁ (.andI ?_ ?_)
  · ipra_enter [hi] using [subst_data,subst_inst2]
    ipra_scope i sh Δ shifting [a,b,p,x,y]
    have qf := hf.andE₂.andE₁.allOpen.wk.impE hi
    have qg := hg.andE₂.andE₁.allOpen.wk.impE hi
    have qh := hh.andE₂.andE₁.allOpen.wk.impE hi
    ipra_cases lt_or_le p' a' as [lo,ge] with [qf,qg,qh]
    · ipra_rw [first f g h i b' y' lo,first f g h i b' x' lo,qf]
    · ipra_cases lt_or_le p' (a'+b') as [mi,hi'] with [ge,qg,qh]
      · ipra_rw [middle f g h i y' ge mi,middle f g h i x' ge mi,qg]
      · ipra_rw [last f g h i y' hi',last f g h i x' hi',qh]
  · ipra_enter [hi] using [subst_data,subst_inst2]
    ipra_scope i sh Δ shifting [a,b,p,x]
    have qf := hf.andE₂.andE₂.allOpen.wk.impE hi
    have qg := hg.andE₂.andE₂.allOpen.wk.impE hi
    have qh := hh.andE₂.andE₂.allOpen.wk.impE hi
    ipra_cases lt_or_le p' a' as [lo,ge] with [qf,qg,qh]
    · exact (first _ _ _ _ _ _ lo).eqTrans qf
    · ipra_cases lt_or_le p' (a'+b') as [mi,hi'] with [ge,qg,qh]
      · exact (middle _ _ _ _ _ ge mi).eqTrans qg
      · exact (last _ _ _ _ _ hi').eqTrans qh

theorem three_width (p a b : PTm n)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift W)))
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 g (var 0) (Syn.shift x)) (Syn.shift W)))
    (hh : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 h (var 0) (Syn.shift x)) (Syn.shift W))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 (body f g h) (var 0) (Syn.shift (pairT p (data a b x)))) (Syn.shift W)) := by
  ipra_enter [hi] using [subst_data,subst_inst2]
  ipra_scope i sh Δ shifting [a,b,p,x]
  have qf := hf.allOpen.wk.impE hi
  have qg := hg.allOpen.wk.impE hi
  have qh := hh.allOpen.wk.impE hi
  ipra_cases lt_or_le p' a' as [lo,ge] with [qf,qg,qh]
  · exact le_congr (first _ _ _ _ _ _ lo).eqSymm (.eqRefl _) qf
  · ipra_cases lt_or_le p' (a'+b') as [mi,hi'] with [ge,qg,qh]
    · exact le_congr (middle _ _ _ _ _ ge mi).eqSymm (.eqRefl _) qg
    · exact le_congr (last _ _ _ _ _ hi').eqSymm (.eqRefl _) qh

#print axioms three_prepend
#print axioms three_width

end LeanProofs.IPRA.Combinatorics.Occupancy

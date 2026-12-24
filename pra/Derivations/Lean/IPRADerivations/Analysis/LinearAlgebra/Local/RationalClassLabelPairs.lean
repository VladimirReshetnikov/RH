import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassLabels

/-! # Equal labels are exactly equal pairs on active classes

Decoding a label may change the class address, but both tag values
are preserved. The principal class has label zero. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.BoundedClasses
open RationalMatrixAlgebra (identityMat)

variable {Γ : List (Fm PTm 1)} {b : ClassImage} {a u : PTm 1}

theorem label_iff (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D)
    (ha : Γ ⊢[PRAAx] classBit b.E b.e b.d b.D a ≐ one)
    (hu : Γ ⊢[PRAAx] classBit b.E b.e b.d b.D u ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (b.label a ≐ b.label u)
      ((inst2 b.F a (var 0) ≐ inst2 b.F u (var 0)) ⋏
       (inst2 b.G a (var 0) ≐ inst2 b.G u (var 0))) := by
  ipra_rcases seed_spec ord ha as ⟨sa,ea⟩
  ipra_rcases seed_spec ord hu as ⟨su,eu⟩
  have h := joint_index_iff (b.column b.F) (b.column b.G) (var 0) sa su
  simp only [column_at] at h
  have left (f : PTm 2) := congrInst2 f ea (.eqRefl (var 0))
  have right (f : PTm 2) := congrInst2 f eu (.eqRefl (var 0))
  refine .iffI (.impI ?_) (.impI ?_)
  · ipra_rcases h.wk.iffMp .hyp0 as ⟨p,q⟩
    exact .andI (ipra_chain [(left b.F).wk.eqSymm,p,(right b.F).wk])
      (ipra_chain [(left b.G).wk.eqSymm,q,(right b.G).wk])
  · exact h.wk.iffMpr (.andI (ipra_chain [(left b.F).wk,Prf.hyp0.andE₁,(right b.F).wk.eqSymm])
      (ipra_chain [(left b.G).wk,Prf.hyp0.andE₂,(right b.G).wk.eqSymm]))

theorem decode_pair (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D)
    (ha : Γ ⊢[PRAAx] classBit b.E b.e b.d b.D a ≐ one) :
    let u := b.decode (b.label a)
    Γ ⊢[PRAAx] (inst2 b.F u (var 0) ≐ inst2 b.F a (var 0)) ⋏
      (inst2 b.G u (var 0) ≐ inst2 b.G a (var 0)) := by
  ipra_rcases decode_spec ord (label_lt ord ha) as ⟨hu,eq⟩
  exact (label_iff ord hu ha).iffMp eq

theorem label_principal (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D) :
    Γ ⊢[PRAAx] b.label (classIndex b.E b.e b.d b.D (identityMat b.d)) ≐ zero := by
  have eq : Γ ⊢[PRAAx] b.address zero ≐ classIndex b.E b.e b.d b.D (identityMat b.d) :=
    (unit_row ord (Common.one_le_succ _)).andE₂.andE₂
  unfold label seed
  ipra_rw [← eq] using [subst_index,subst_classSeed]
  exact label_zero ord

#print axioms label_iff
#print axioms decode_pair
#print axioms label_principal

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

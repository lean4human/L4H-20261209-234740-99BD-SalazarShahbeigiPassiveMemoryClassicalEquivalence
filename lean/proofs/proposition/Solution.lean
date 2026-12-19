-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.QuantumChannels.PassiveMemoryNonclassicalRefutation

open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open D5.S3.QuantumChannels.PassiveMemoryNonclassicalRefutation

private theorem passiveMemory_withMemory_eq {d r : ℕ} (E : KrausChannel (Fin d))
    (X : Mat (Fin d × Fin r)) :
    PassiveMemory.withMemory E X =
      MatrixMap.kron (act E) (LinearMap.id : MatrixMap (Fin r) (Fin r) ℂ) X := by
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨k, b⟩
  rw [MatrixMap.kron_def] <;> rfl

private theorem passiveMemory_implemented_eq {d r : ℕ}
    (τ : PassiveMemory.DensityState (Fin r)) (Nen Nde : KrausChannel (Fin d × Fin r))
    (E : KrausChannel (Fin d)) :
    PassiveMemory.implemented τ Nen Nde E = ⇑(implemented τ Nen Nde E) := by
  funext X
  unfold PassiveMemory.implemented
  rw [passiveMemory_withMemory_eq] <;> rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  intro d r hd hr τ Nen Nde C hImpl hPassive
  refine h d r hd hr τ Nen Nde C ?_ hPassive
  refine ⟨hImpl.1, ?_⟩
  intro E
  -- The target's channel and the library's linear map are only propositionally equal,
  -- so rewrite with that equation; the Choi matrices and Kraus actions then agree by definition.
  rw [passiveMemory_implemented_eq τ Nen Nde E]
  exact hImpl.2 E

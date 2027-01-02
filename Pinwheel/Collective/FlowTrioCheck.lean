import Pinwheel.Collective.FlowTrio

/-! Small kernel decisions on the three discovered words. A missing
role invalidates the proper exchange. -/
namespace Pinwheel.Collective.Flow.Trio

open Screen Role

theorem proper_check : checks (tape proper) nobody id false = true := by
  decide +kernel

theorem full_check : checks (tape full) nobody everybody false = true := by
  decide +kernel

theorem put_check : checks (tape put) nobody id true = true := by
  decide +kernel

theorem missing : let g := board not nobody
    predicts g (tape proper) (enroll (result g nobody id false)) = false ∧
    predicts g (tape proper) (enroll everybody) = true := by
  decide +kernel

theorem opens : (casesOf.all fun u => casesOf.all fun v =>
    let g := board u v
    predicts g (tape stem) (if matchesAll g nobody then enroll everybody else blocked Prod.snd)) = true := by
  decide +kernel

end Pinwheel.Collective.Flow.Trio

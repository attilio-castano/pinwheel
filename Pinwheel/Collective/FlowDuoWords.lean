import Pinwheel.Collective.FlowDuo

/-! Let D be true and E false. Only the first ballot and the all-late
ballot use the third local choice. Test either interpretation of same. -/
namespace Pinwheel.Collective.Flow.Duo

open Screen Role

def ballot (u v : Choice) : Cmd Bool := .vote fun i => if i then u else v

def intoD := ballot .cross .early
def intoE := ballot .early .cross
def clear := ballot .early .early
def block := ballot .same .same
def hold := ballot .cross .cross

def stem := [ballot .cross .same,intoD,Cmd.A nobody]

def proper := stem ++ [intoD,block,Cmd.A nobody,Cmd.A not,intoD,intoD,Cmd.A id,intoE,clear]
def full := stem ++ [intoE,block,Cmd.A id,hold,Cmd.A everybody,clear]
def put := stem ++ [intoE,clear]

theorem proper_check (b : Bool) : checks (tape b proper) nobody id false = true := by
  cases b <;> decide +kernel

theorem full_check (b : Bool) : checks (tape b full) nobody everybody false = true := by
  cases b <;> decide +kernel

theorem put_check (b : Bool) : checks (tape b put) nobody id true = true := by
  cases b <;> decide +kernel

end Pinwheel.Collective.Flow.Duo

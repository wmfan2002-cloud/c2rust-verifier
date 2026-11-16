"""Re-solve saved scalar queries without model calls, compilers or native code."""
import argparse,json
from pathlib import Path

def main():
    import cvc5
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--results',type=Path,required=True);a=p.parse_args();rows=[]
    for path in sorted(a.results.rglob('query.smt2')):
        expected=json.loads((path.parent/'solver-result.json').read_text())['solver_result']
        solver=cvc5.Solver();solver.setOption('tlimit-per','30000');parser=cvc5.InputParser(solver)
        parser.setFileInput(cvc5.InputLanguage.SMT_LIB_2_6,str(path));answers=[]
        while not (command:=parser.nextCommand()).isNull():
            answer=command.invoke(solver,parser.getSymbolManager()).strip()
            if answer:answers.append(answer)
        if answers!=[expected]:raise RuntimeError('Saved query result differs: '+str(path))
        rows.append({'query':str(path.relative_to(a.results)),'answer':expected,'replayed':True})
        del command,parser,solver
    if not rows:raise RuntimeError('No saved queries found')
    print(json.dumps({'queries':len(rows),'results':rows},indent=2))
    return 0
if __name__=='__main__':raise SystemExit(main())

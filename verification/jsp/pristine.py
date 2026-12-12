# Second clean run. Only submitted files are present outside the Lake dependency directory.
import os, subprocess as sp, hashlib, json, time
from pathlib import Path as P
os.chdir('/pristine')
out=P('/audit/pristine')
out.mkdir()
def run(name,*cmd):
    start=time.monotonic()
    log=out/(name+'.log')
    with log.open('wb') as f:p=sp.run(cmd,stdout=f,stderr=sp.STDOUT,timeout=680)
    seconds=round(time.monotonic()-start,2)
    with (out/'commands.jsonl').open('a') as f:print(json.dumps(dict(label=name,argv=cmd,exit=p.returncode,cwd=os.getcwd(),elapsed_sec=seconds,log_sha256=hashlib.sha256(log.read_bytes()).hexdigest())),file=f)
    print(name,p.returncode,seconds,flush=True)
    p.check_returncode()
    return log.read_text().strip()
assert not P('.lake/build').exists()
assert run('head','git','rev-parse','HEAD')==json.loads(P('/audit/targets.json').read_bytes())['project']['commit']
assert not run('before','git','status','--porcelain','-uall')
run('digests','sha256sum','-c','SHA256SUMS')
for stage in ['start','end']:
    checks=[]
    for pkg in json.loads(P('lake-manifest.json').read_bytes())['packages']:
        d='.lake/packages/'+pkg['name']
        h=sp.check_output(['git','-C',d,'rev-parse','HEAD'],text=True).strip()
        dirty=sp.check_output(['git','-C',d,'status','--porcelain','-uno'],text=True).strip()
        assert not dirty and h==pkg['rev']
        checks.append([pkg['name'],pkg['url'],h,dirty])
    (out/(stage+'.json')).write_text(json.dumps(checks,indent=2))
    if stage=='start':
        run('build','lake','build')
        run('module','lake','build','+TruncatedSums')
        for path in ['TruncatedSums','Check','Inspect']:
            run(path,'lake','env','lean','-j1','-s','65536',path+'.lean')
assert not run('after','git','status','--porcelain','-uall')
print('Pristine verification passed.',flush=True)
